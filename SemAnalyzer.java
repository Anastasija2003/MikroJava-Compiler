package rs.ac.bg.etf.pp1;


import org.apache.log4j.Logger;

import rs.ac.bg.etf.pp1.ast.*;
import rs.etf.pp1.symboltable.Tab;
import rs.etf.pp1.symboltable.concepts.*;

import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.Stack;

public class SemAnalyzer extends VisitorAdaptor {
	
	boolean errorDetected = false;
	Logger log = Logger.getLogger(getClass());
	private Obj currentProgram = Tab.noObj;
	private Struct boolType = Tab.find("bool").getType();
	private Obj mainMethod=null;
	private Struct currentType = null;
	private Struct currentEnum = null;
	private Struct constType = null;
	private int constant = -1;
	private Obj currentMethod=null;
	private Struct currentClass=null;
	private int enumVal=0;
	private boolean abstractClass = false;
	private Struct parentClass = null;
	private Map<Struct,Set<Obj>> abstractMethodsPerClass = new HashMap<>();
	private boolean returnHappened = false;
	private int forLoopDepth = 0;
	private int switchDepth = 0;
	private Stack<Set<Integer>> cases = new Stack<Set<Integer>>();
	private static final Map<Obj, Struct> methodOwner = new HashMap<>();
	private Map<String, Obj> currentClassMembers = new HashMap<>();
	private static Map<Obj, Obj> implementationMethod = new HashMap<>();
	//semanticka
	private boolean nextVarIsFinal = false;
	private static Set<String> finalVars = new HashSet<>();
	private static Set<String> assignedFinals = new HashSet<>();
	//runtime
	private static Map<String, Integer> finalFlagAdrs = new HashMap<>();
	private static int finalFlagCounter = 0;
	
	static int nVars;
	
	public static Obj getImplementationMethod(Obj method) {
	    Obj impl = implementationMethod.get(method);
	    return impl != null ? impl : method;
	}
	
	public static int variables() {
		return nVars;
	}
	
	public static boolean isClassMethod(Obj m) {
	    return methodOwner.containsKey(m);
	}

	public static Struct getMethodOwner(Obj m) {
	    return methodOwner.get(m);
	}
	
	
	private String objToString(Obj obj) {
	    StringBuilder sb = new StringBuilder();
	    
	    switch(obj.getKind()) {
	        case Obj.Con: sb.append("Con "); break;
	        case Obj.Var: sb.append("Var "); break;
	        case Obj.Type: sb.append("Type "); break;
	        case Obj.Meth: sb.append("Meth "); break;
	        case Obj.Fld: sb.append("Fld "); break;
	        case Obj.Prog: sb.append("Prog "); break;
	        default: sb.append("Obj "); break;
	    }
	    
	    sb.append(obj.getName()).append(": ");
	    sb.append(typeToString(obj.getType()));
	    sb.append(", ").append(obj.getAdr());
	    sb.append(", ").append(obj.getLevel());
	    
	    return sb.toString();
	}

	private String typeToString(Struct type) {
	    if (type == null) return "notype";
	    if (type == boolType) return "bool";
	    switch(type.getKind()) {
	        case Struct.None: return "notype";
	        case Struct.Int: return "int";
	        case Struct.Char: return "char";
	        case Struct.Array: return "Arr of " + typeToString(type.getElemType());
	        case Struct.Class: return "Class";
	        case Struct.Enum: return "Enum";
	    }
	    return "notype";
	}
	
	private List<Obj> getParams(Obj meth){
	    List<Obj> params = new LinkedList<Obj>();
	    
	    if (meth == currentMethod) {
	        for (Obj par : Tab.currentScope().values()) {
	            if (par.getFpPos() > 0 && !par.getName().equals("this") 
	                    && par.getKind() == Obj.Var) {
	                params.add(par);
	            }
	        }
	    } else {
	        for (Obj par : meth.getLocalSymbols()) {
	            if (par.getFpPos() > 0 && !par.getName().equals("this") 
	                    && par.getKind() == Obj.Var) {
	                params.add(par);
	            }
	        }
	    }
	    return params;
	}
	
	private boolean isValidOverride(Obj childMeth, Obj parentMeth) {
		if(!childMeth.getType().compatibleWith(parentMeth.getType())) return false;
		if(childMeth.getLevel() != parentMeth.getLevel()) return false;
		
		List<Obj> childParams = getParams(childMeth);
		List<Obj> parentParams = getParams(parentMeth);
		
		if(childParams.size() != parentParams.size()) return false;
		
		for(int i = 0; i<childParams.size();i++) {
			if(!childParams.get(i).getType().compatibleWith(parentParams.get(i).getType())) return false;
		}
		return true;
	}
	
	private boolean isEnumOrInt(Struct str) {
		return str.getKind() == Struct.Int || str.getKind() == Struct.Enum;
	}
	
	private boolean isAssignableTo(Struct src, Struct dest) {
	    if (src == null || dest == null) return false;
	    if (src == dest) return true;

	    if (isEnumOrInt(src) && isEnumOrInt(dest)) return true;

	    if (src == Tab.nullType) {
	        return dest.getKind() == Struct.Class || dest.getKind() == Struct.Array;
	    }

	    if (src.getKind() == Struct.Class && dest.getKind() == Struct.Class) {
	        Struct curr = src;
	        while (curr != null) {
	            if (curr == dest) return true;
	            curr = curr.getElemType();
	        }
	        return false;
	    }

	    if (src.getKind() == Struct.Array && dest.getKind() == Struct.Array) {
	        return isAssignableTo(src.getElemType(), dest.getElemType());
	    }

	    return src.assignableTo(dest);
	}
	
	
	public void report_error(String message, SyntaxNode info) {
		errorDetected = true;
		StringBuilder msg = new StringBuilder(message);
		int line = (info == null) ? 0: info.getLine();
		if (line != 0)
			msg.append (" na liniji ").append(line);
		log.error(msg.toString());
	}
	
	public void report_info(String message, SyntaxNode info) {
		StringBuilder msg = new StringBuilder(message); 
		int line = (info == null) ? 0: info.getLine();
		if (line != 0)
			msg.append (" na liniji ").append(line);
		log.info(msg.toString());
	}
	
	
	@Override
	public void visit(ProgramName programName) {
		implementationMethod.clear();
		currentProgram = Tab.insert(Obj.Prog, programName.getI1(), Tab.noType);
		Tab.openScope();
	}
	
	@Override
	public void visit(Program program) {
		this.nVars = Tab.currentScope().getnVars();
		Tab.chainLocalSymbols(currentProgram);
		Tab.closeScope();
		currentProgram=null;
		if(mainMethod==null || mainMethod.getLevel()>0) {
			report_error("Program nema adekvatnu main metodu",program);
		}
	}
	
	
	@Override 
	public void visit(NumCharBoolConst_num n) {
		constant=n.getN1();
		constType = Tab.intType;
	}
	
	@Override 
	public void visit(NumCharBoolConst_char c) {
		constant=c.getC1();
		constType = Tab.charType;
	}
	
	@Override 
	public void visit(NumCharBoolConst_bool b) {
		constant=b.getB1();
		constType = boolType;
	}
	
	@Override
	public void visit(ConstDecl constDecl) {
		Obj conObj = Tab.find(constDecl.getI1());
		if(conObj!= Tab.noObj) {
			report_error("Dvostruka definicija konstante " + constDecl.getI1(),constDecl);
		}else {
			if(constType.compatibleWith(currentType)) {
				conObj = Tab.insert(Obj.Con, constDecl.getI1(), currentType);
				conObj.setAdr(constant);
			}else {
				report_error("Neadekvatna dodela konstanti " + constDecl.getI1(),constDecl);
			}
		}
	}
	
	
	@Override
	public void visit(VarDecl_notarray var) {
		Obj varObj = Tab.currentScope().findSymbol(var.getI1());
		
		if(varObj==null || varObj==Tab.noObj) {
			if(currentClass!=null && currentMethod==null) {
				varObj = Tab.insert(Obj.Fld, var.getI1(), currentType);
				varObj.setLevel(2);
				currentClassMembers.put(varObj.getName(), varObj);
			}else {
				varObj = Tab.insert(Obj.Var, var.getI1(), currentType);
			}
		}else {
			if(varObj.getKind() == Obj.Fld && currentClass != null && currentMethod == null) {
				report_error("Ne moze se redefinisati nasledjeno polje " + var.getI1(),var);
			}else {
				report_error("Dvostruka definicija " + var.getI1(),var);
			}
		}
		//semanticka
		/*
		if(nextVarIsFinal) {
	        finalVars.add(var.getI1());
	    }*/
		if(nextVarIsFinal) {
		    finalVars.add(var.getI1());
		    finalFlagAdrs.put(var.getI1(), finalFlagCounter);
		    finalFlagCounter++;
		}
	}
	
	@Override
	public void visit(VarDecl_array var) {
		Obj varObj = Tab.currentScope().findSymbol(var.getI1());
		
		if(varObj==null || varObj==Tab.noObj) {
			if(currentClass!=null && currentMethod==null) {
				varObj = Tab.insert(Obj.Fld, var.getI1(), new Struct(Struct.Array, currentType));
				varObj.setLevel(2);
				currentClassMembers.put(varObj.getName(), varObj);
			}else {
				varObj = Tab.insert(Obj.Var, var.getI1(), new Struct(Struct.Array, currentType));
			}
		}else {
			if(varObj.getKind() == Obj.Fld && currentClass != null && currentMethod == null) {
				report_error("Ne moze se redefinisati nasledjeno polje " + var.getI1(),var);
			}else {
				report_error("Dvostruka definicija " + var.getI1(),var);
			}
		}
		//semanticka
		/*
		if(nextVarIsFinal) {
	        finalVars.add(var.getI1());
	    }*/
		if(nextVarIsFinal) {
		    finalVars.add(var.getI1());
		    finalFlagAdrs.put(var.getI1(), finalFlagCounter);
		    finalFlagCounter++;
		}
	}
	
	
	@Override
	public void visit(EnumName name) {
		Obj enumObj = Tab.find(name.getI1());
		if(enumObj != Tab.noObj) {
			report_error("Dvostruka definicija "+ name.getI1(),name);
		}else {
			currentEnum= new Struct(Struct.Enum);
			enumObj = Tab.insert(Obj.Type, name.getI1(), currentEnum);
			enumVal = 0;
			Tab.openScope();
		}
	}
	
	@Override
	public void visit(EnumDecl_noValue enumDecl) {
		Obj enumObj = Tab.currentScope().findSymbol(enumDecl.getI1());
		if(enumObj==null) {
			enumObj = Tab.insert(Obj.Fld,enumDecl.getI1(),Tab.intType);
			enumObj.setAdr(enumVal);
			enumObj.setLevel(2);
			enumVal++;
		}else {
			report_error("Dvostruka definicija u jednom nabrajanju " + enumDecl.getI1(),enumDecl);
		}
	}
	
	@Override
	public void visit(EnumDecl_value enumDecl) {
		Obj enumObj = Tab.currentScope().findSymbol(enumDecl.getI1());
		if(enumObj==null) {
			enumObj = Tab.insert(Obj.Fld,enumDecl.getI1(),Tab.intType);
			enumObj.setAdr(enumDecl.getN2());
			enumObj.setLevel(2);
			enumVal = enumDecl.getN2()+1;
		}else {
			report_error("Dvostruka definicija u jednom nabrajanju " + enumDecl.getI1(),enumDecl);
		}
	}
	
	@Override
	public void visit(EnumDeclList enumDecl) {
		Tab.chainLocalSymbols(currentEnum);
		Tab.closeScope();
		currentEnum = null;
	}
	
	
	@Override
	public void visit(MethodRetName_void methDecl) {
	    Obj methObj = Tab.currentScope().findSymbol(methDecl.getI1());
	    if(methObj == null || methObj == Tab.noObj) {
	        currentMethod = Tab.insert(Obj.Meth, methDecl.getI1(), Tab.noType);
	        methDecl.obj = currentMethod;
	        Tab.openScope();
	        if(currentClass != null) {
	        	currentClassMembers.put(currentMethod.getName(), currentMethod);
	            Obj thisObj = Tab.insert(Obj.Var, "this", currentClass);
	            thisObj.setFpPos(1);
	            currentClassMembers.put(thisObj.getName(), thisObj);
	        	methodOwner.put(currentMethod, currentClass);
	        }
	        if(methDecl.getI1().equalsIgnoreCase("main")) {
	            mainMethod = currentMethod;
	        }
	    } else {
	        report_error("Dvostruka definicija metode: " + methDecl.getI1(), methDecl);
	    }
	}
	
	@Override
	public void visit(MethodRetName_type methDecl) {
	    Obj methObj = Tab.currentScope().findSymbol(methDecl.getI2());
	    if(methObj == null || methObj == Tab.noObj) {
	        currentMethod = Tab.insert(Obj.Meth, methDecl.getI2(), currentType);
	        methDecl.obj = currentMethod;
	        
	        Tab.openScope();
	        if(currentClass != null) {
	        	currentClassMembers.put(currentMethod.getName(), currentMethod);
	            Obj thisObj = Tab.insert(Obj.Var, "this", currentClass);
	            thisObj.setFpPos(1);
	        	methodOwner.put(currentMethod, currentClass);
	        }
	    } else {
	        report_error("Dvostruka definicija metode: " + methDecl.getI2(), methDecl);
	    }
	}
	
	@Override
	public void visit(MethodDecl methDecl) {
		if(currentMethod != null) {
			if(currentMethod.getType() != Tab.noType && !returnHappened) {
				report_error("Ne postoji return iskaz u ne void metodi",methDecl);
			}
			Tab.chainLocalSymbols(currentMethod);
			Tab.closeScope();
			currentMethod = null;
			returnHappened = false;
		}
	}
	
	
	@Override
	public void visit(FormParsDecl_array formPars) {
		Obj varObj = null;
		if(currentMethod==null) {
			report_error("Semanticka greska. [FormPar_var]", formPars);
			return;
		}
		
		varObj = Tab.currentScope().findSymbol(formPars.getI2());
		if(varObj == null || varObj == Tab.noObj) {
			varObj = Tab.insert(Obj.Var, formPars.getI2(), new Struct(Struct.Array, currentType));
			varObj.setFpPos(1);
			currentMethod.setLevel(currentMethod.getLevel() + 1);
		}else {
			report_error("Dvostruka definicija formalnog parametra: " + formPars.getI2(), formPars);
		}
	}
	
	@Override
	public void visit(FormParsDecl_notarray formPars) {
		Obj varObj = null;
		if(currentMethod==null) {
			report_error("Semanticka greska. [FormPar_var]", formPars);
			return;
		}
		varObj = Tab.currentScope().findSymbol(formPars.getI2());
		if(varObj == null || varObj == Tab.noObj) {
			varObj = Tab.insert(Obj.Var, formPars.getI2(), currentType);
			varObj.setFpPos(1);
			currentMethod.setLevel(currentMethod.getLevel() + 1);
		}else {
			report_error("Dvostruka definicija formalnog parametra: " + formPars.getI2(), formPars);
		}
	}
	
	
	@Override
	public void visit(ClassName className) {
		Obj classObj = Tab.find(className.getI1());
		if(classObj == Tab.noObj) {
			currentClass = new Struct(Struct.Class);
			classObj = Tab.insert(Obj.Type, className.getI1(), currentClass);
			className.obj = classObj;
			Tab.openScope();
	        Tab.insert(Obj.Fld, "tvf", Tab.intType);
		}else {
			report_error("Dvostruka definicija: " + className.getI1(), className);
		}
	}
	
	@Override
	public void visit(ClassDecl classDecl) {
	    if (currentClass != null) {
	        if (parentClass != null) {
	            boolean isParentAbstract = abstractMethodsPerClass.containsKey(parentClass);

	            for (Obj clan : parentClass.getMembers()) {
	                if (clan.getKind() != Obj.Meth) continue;

	                Obj metoda = Tab.currentScope().findSymbol(clan.getName());

	                if (metoda == null) {
	                    boolean parentMethodIsAbstract =
	                            isParentAbstract && abstractMethodsPerClass.get(parentClass).contains(clan);

	                    if (parentMethodIsAbstract) {
	                        report_error("Klasa ne implementira apstraktnu metodu: " + clan.getName(), classDecl);
	                    } else {
	                        Obj nasledjenaMetoda = Tab.insert(Obj.Meth, clan.getName(), clan.getType());
	                        nasledjenaMetoda.setLevel(clan.getLevel());
	                        nasledjenaMetoda.setFpPos(clan.getFpPos());

	                        Tab.openScope();
	                        for (Obj local : clan.getLocalSymbols()) {
	                            Obj obj = Tab.insert(local.getKind(), local.getName(), local.getType());
	                            obj.setAdr(local.getAdr());
	                            obj.setFpPos(local.getFpPos());
	                            obj.setLevel(local.getLevel());
	                        }
	                        Tab.chainLocalSymbols(nasledjenaMetoda);
	                        Tab.closeScope();

	                        implementationMethod.put(nasledjenaMetoda, getImplementationMethod(clan));
	                        methodOwner.put(nasledjenaMetoda, currentClass);
	                    }
	                } else {
	                    if (!isValidOverride(metoda, clan)) {
	                        report_error("Neispravan override metode: " + clan.getName(), classDecl);
	                    } else {
	                        methodOwner.put(metoda, currentClass);
	                        implementationMethod.put(metoda, metoda);
	                    }
	                }
	            }
	        }

	        Tab.chainLocalSymbols(currentClass);
	        Tab.closeScope();
	        currentClass = null;
	    }

	    parentClass = null;
	    currentClassMembers.clear();
	}
	
	@Override
	public void visit(SuperClassName parent) {
		if(currentType.getKind() != Struct.Class) {
			report_error("Roditeljski tip mora biti klasa!", parent);
			return;
		}
		parentClass = currentType;
		currentClass.setElementType(parentClass);
		for(Obj clan : parentClass.getMembers()) {
			if(clan.getKind() != Obj.Fld) continue;
			if(clan.getName().equals("tvf")) continue; 
			Obj nasledjenClan = Tab.insert(clan.getKind(),clan.getName(),clan.getType());
			nasledjenClan.setAdr(clan.getAdr());
			nasledjenClan.setLevel(clan.getLevel());
			nasledjenClan.setFpPos(clan.getFpPos());
		}
	}
	
	
	@Override
	public void visit(AbstractClassName className) {
		Obj classObj = Tab.find(className.getI1());
		if(classObj == Tab.noObj) {
			currentClass = new Struct(Struct.Class);
			classObj = Tab.insert(Obj.Type, className.getI1(), currentClass);
			abstractClass = true;
			abstractMethodsPerClass.put(currentClass,new HashSet<Obj>());
			className.obj = classObj;
			Tab.openScope();
			Tab.insert(Obj.Fld, "tvf", Tab.intType);
		}else {
			report_error("Dvostruka definicija " + className.getI1(),className);
		}
	}
	
	@Override
	public void visit(AbstractMethodRetName_void methodDecl) {
		if(!abstractClass || currentClass==null) {
			report_error("Apstraktne metode mogu biti definisane samo u apstraktnoj klasi",methodDecl);
			return;
		}
		Obj methObj = Tab.currentScope().findSymbol(methodDecl.getI1());
		if(methObj==Tab.noObj || methObj==null) {
			currentMethod = Tab.insert(Obj.Meth,methodDecl.getI1(), Tab.noType);
			currentClassMembers.put(methodDecl.getI1(), currentMethod);
			Tab.openScope();
			Obj thisObj = Tab.insert(Obj.Var, "this", currentClass);
			thisObj.setFpPos(1);
        	methodOwner.put(currentMethod, currentClass);
		}else {
			report_error("Dvostruka definicija " + methodDecl.getI1(),methodDecl);
		}
	}
	
	@Override
	public void visit(AbstractMethodRetName_type methodDecl) {
		if(!abstractClass || currentClass==null) {
			report_error("Apstraktne metode mogu biti definisane samo u apstraktnoj klasi",methodDecl);
			return;
		}
		Obj methObj = Tab.currentScope().findSymbol(methodDecl.getI2());
		if(methObj==Tab.noObj || methObj==null) {
			currentMethod = Tab.insert(Obj.Meth,methodDecl.getI2(), currentType);
			currentClassMembers.put(methodDecl.getI2(), currentMethod);
			Tab.openScope();
			Obj thisObj = Tab.insert(Obj.Var, "this", currentClass);
			thisObj.setFpPos(1);
        	methodOwner.put(currentMethod, currentClass);
		}else {
			report_error("Dvostruka definicija " + methodDecl.getI2(),methodDecl);
		}
	}
	
	@Override
	public void visit(AbstractMethodDecl absDecl) {
		Tab.chainLocalSymbols(currentMethod);
		abstractMethodsPerClass.get(currentClass).add(currentMethod);
		Tab.closeScope();
		currentMethod=null;
	}
	
	@Override
	public void visit(AbstractClassDecl classDecl) {
	    if (currentClass != null) {
	        if (parentClass != null) {
	            boolean isParentAbstract = abstractMethodsPerClass.containsKey(parentClass);

	            for (Obj clan : parentClass.getMembers()) {
	                if (clan.getKind() != Obj.Meth) continue;

	                Obj metoda = Tab.currentScope().findSymbol(clan.getName());

	                if (metoda == null) {
	                    Obj nasledjenaMetoda = Tab.insert(Obj.Meth, clan.getName(), clan.getType());
	                    nasledjenaMetoda.setLevel(clan.getLevel());
	                    nasledjenaMetoda.setFpPos(clan.getFpPos());

	                    Tab.openScope();
	                    for (Obj local : clan.getLocalSymbols()) {
	                        Obj obj = Tab.insert(local.getKind(), local.getName(), local.getType());
	                        obj.setAdr(local.getAdr());
	                        obj.setFpPos(local.getFpPos());
	                        obj.setLevel(local.getLevel());
	                    }
	                    Tab.chainLocalSymbols(nasledjenaMetoda);
	                    Tab.closeScope();

	                    if (isParentAbstract && abstractMethodsPerClass.get(parentClass).contains(clan)) {
	                        abstractMethodsPerClass.get(currentClass).add(nasledjenaMetoda);
	                    }

	                    implementationMethod.put(nasledjenaMetoda, getImplementationMethod(clan));
	                    methodOwner.put(nasledjenaMetoda, currentClass);
	                } else {
	                    if (!isValidOverride(metoda, clan)) {
	                        report_error("Neispravan override metode: " + clan.getName(), classDecl);
	                    } else {
	                        methodOwner.put(metoda, currentClass);
	                        implementationMethod.put(metoda, metoda);
	                    }
	                }
	            }
	        }

	        Tab.chainLocalSymbols(currentClass);
	        Tab.closeScope();
	        currentClass = null;
	    }

	    parentClass = null;
	    abstractClass = false;
	    currentClassMembers.clear();
	}
	
	@Override
	public void visit(Type type) {
		Obj typeObj = Tab.find(type.getI1());
		if(typeObj == Tab.noObj) {
			report_error("Nepostojeci tip podatka: " + type.getI1(), type);
			currentType = Tab.noType;
		}
		else if(typeObj.getKind() != Obj.Type) {
			report_error("Neadekvatan tip podatka: " + type.getI1(), type);
			currentType = Tab.noType;
		}
		else
			currentType = typeObj.getType();
	}
	
	
	@Override
	public void visit(DesignatorName desName) {
		Obj des = Tab.find(desName.getI1());
	
		if(des==null || des==Tab.noObj) {
			if(currentClass != null && parentClass != null) {
		       for(Obj clan : parentClass.getMembers()) {
		           if(clan.getName().equals(desName.getI1())) {
		        	   desName.obj = clan;
		        	   report_info("Pretraga na " + desName.getLine() + "(" + desName.getI1() + "), nadjeno " + objToString(clan), null);
		               return;
		           }
		        }
		    }
			report_error("Pretraga na " + desName.getLine() + "(" + desName.getI1() + ") nije nadjeno", null);
			desName.obj = Tab.noObj;
			return;
		}
		desName.obj = des;
		report_info("Pretraga na " + desName.getLine() + "(" + desName.getI1() + "), nadjeno " + objToString(des), null);
	}
	
	@Override
	public void visit(Designator_name desName) {
		desName.obj = desName.getDesignatorName().obj;
	}
	
	@Override
	public void visit(Designator_ident desIdent) {
		Obj leftObj = desIdent.getDesignator().obj;
		
		if(leftObj == Tab.noObj) {
			desIdent.obj = Tab.noObj;
			return;
		}
		
		Struct leftType = leftObj.getType();
		if(leftType.getKind() != Struct.Class && leftType.getKind() != Struct.Enum) {
			report_error("Pristup polju '.' dozvoljen je samo za klase i enume",desIdent);
			desIdent.obj = Tab.noObj;
			return;
		}
		
		if(leftType == currentClass) {
	        Obj member = currentClassMembers.get(desIdent.getI2());
	        if(member == null) {
	        	if(parentClass != null) {
	                for(Obj clan : parentClass.getMembers()) {
	                    if(clan.getName().equals(desIdent.getI2())) {
	                        desIdent.obj = clan;
	                        report_info("Pretraga na " + desIdent.getLine() + "(" + desIdent.getI2() + "), nadjeno " + objToString(clan), null);
	                        return;
	                    }
	                }
	            }
	            report_error("Ne postoji polje/metoda " + desIdent.getI2(), desIdent);
	            desIdent.obj = Tab.noObj;
	            return;
	        }
	        desIdent.obj = member;
	        report_info("Pretraga na " + desIdent.getLine() + "(" + desIdent.getI2() + "), nadjeno " + objToString(member), null);
	        return;
	    }
		
		for(Obj mem: leftType.getMembers()) {
			if(mem.getName().equals(desIdent.getI2())) {
				desIdent.obj = mem;
				report_info("Pretraga na " + desIdent.getLine() + "(" + desIdent.getI2() + "), nadjeno " + objToString(mem), null);
				return;
			}
		}
		report_error("Ne postoji polje/metoda " + desIdent.getI2(),desIdent);
		desIdent.obj = Tab.noObj;
	}
	
	@Override
	public void visit(Designator_length desLength) {
		Obj leftObj = desLength.getDesignator().obj;
		
		if(leftObj == Tab.noObj) {
			desLength.obj = Tab.noObj;
			return;
		}
		
		if(leftObj.getType().getKind() != Struct.Array) {
			report_error("Pristup .length dozvoljen samo za nizove", desLength);
			desLength.obj = Tab.noObj;
			return;
		}
		
		desLength.obj = new Obj(Obj.Elem,"length",Tab.intType);
	}
	
	@Override
	public void visit(Designator_array desArray) {
		Obj leftObj = desArray.getDesignator().obj;
		
		if(leftObj == Tab.noObj) {
			desArray.obj = Tab.noObj;
			return;
		}
		
		if(leftObj.getType().getKind() != Struct.Array) {
			report_error("Indeksiranje je dozvoljeno samo za nizove", desArray);
			desArray.obj = Tab.noObj;
			return;
		}
		
		if(!isEnumOrInt(desArray.getExpr().struct)) {
			report_error("Indeks mora biti tipa int", desArray);
	        desArray.obj = Tab.noObj;
	        return;
		}
		
		Struct elemType = leftObj.getType().getElemType();
	    desArray.obj = new Obj(Obj.Elem, leftObj.getName(), elemType);
	    report_info("Pristup elementu niza " + leftObj.getName(), desArray);
	}
	
	
	@Override
	public void visit(Factor_d factorD) {
		Obj des = factorD.getDesignator().obj;
		factorD.struct = des.getType();
	}
	
	@Override
	public void visit(Factor_brackets factorB) {
		Obj obj = factorB.getDesignator().obj;
		if(obj.getKind() != Obj.Meth) {
			report_error("Nije funkcija: " + obj.getName(),factorB);
			factorB.struct = Tab.noType;
			return;
		}else {
			if(getParams(factorB.getDesignator().obj).size()>0) {
				report_error("Nije dobar poziv metode " + factorB.getDesignator().obj.getName(),factorB);
			}
		}
		factorB.struct = obj.getType();
		report_info("Poziv funkcije " + obj.getName(), factorB);
	}
	
	@Override
	public void visit(Factor_act factorA) {
		Obj obj = factorA.getDesignator().obj;
		if(obj.getKind() != Obj.Meth) {
			report_error("Nije funkcija: " + obj.getName(),factorA);
			factorA.struct = Tab.noType;
			return;
		}else {
			List<Struct> fpList = new LinkedList<Struct>();
			for(Obj par : getParams(factorA.getDesignator().obj)) {
				fpList.add(par.getType());
			}
			
			ActParCounter apc = new ActParCounter();
			factorA.getActPars().traverseBottomUp(apc);
			List<Struct> apcList = apc.actParList;
			
			if(obj.getName().equals("chr")) {
	            if(apcList.size() != 1 || !isEnumOrInt(apcList.get(0))) {
	                report_error("chr() zahteva argument tipa int", factorA);
	            }
	        } else if(obj.getName().equals("ord")) {
	            if(apcList.size() != 1 || apcList.get(0) != Tab.charType) {
	                report_error("ord() zahteva argument tipa char", factorA);
	            }
	        } else if(obj.getName().equals("len")) {
	            if(apcList.size() != 1 || apcList.get(0).getKind() != Struct.Array) {
	                report_error("len() zahteva argument tipa niz", factorA);
	            }
	        }else {
	        	if(fpList.size() != apcList.size() ) {
					report_error("Nije dobar poziv metode " + factorA.getDesignator().obj.getName(),factorA);
					factorA.struct = obj.getType();
					return;
				}
	        	for(int i = 0;i<fpList.size();i++) {
					if(!isAssignableTo(apcList.get(i),fpList.get(i))) {
						report_error("Nije dobar poziv metode " + factorA.getDesignator().obj.getName(),factorA);
					}
				}
	        }
		}
		factorA.struct = obj.getType();
		report_info("Poziv funkcije " + obj.getName(), factorA);
	}
	
	@Override
	public void visit(Factor_num factorNum) {
		factorNum.struct = Tab.intType;
	}
	
	@Override
	public void visit(Factor_char factorChar) {
		factorChar.struct = Tab.charType;
	}
	
	@Override
	public void visit(Factor_bool factorBool) {
		factorBool.struct = boolType;
	}	
	
	@Override
	public void visit(Factor_new factorNew) {
		if(currentType.getKind() != Struct.Class) {
			report_error("New moze samo uz klasu", factorNew);
			factorNew.struct = Tab.noType;
		}else {
			if(abstractMethodsPerClass.get(currentType)!=null) {
				report_error("Ne moze se instancirati apstraktna klasa",factorNew);
				factorNew.struct =currentType;
				return;
			}
			factorNew.struct = currentType;
			report_info("Kreiranje objekta klase " + factorNew.getType().getI1(), factorNew);
		}
	}
	
	@Override
	public void visit(Factor_newexpr factor) {
		if(!isEnumOrInt(factor.getExpr().struct)) {
			report_error("U kockastim zagradama mora biti int tip",factor);
			factor.struct = Tab.noType;
			return;
		}
		factor.struct = new Struct(Struct.Array,currentType);
	}
	
	@Override
	public void visit(Factor_expr factor) {
		factor.struct = factor.getExpr().struct;
	}
	
	
	@Override
	public void visit(SignedFactor factor) {
		if(!isEnumOrInt(factor.getFactor().struct) && (factor.getSign() instanceof Sign_neg)) {
			report_error("Minus moze samo ispred int tipa",factor);
			factor.struct = Tab.noType;
			return;
		}
		factor.struct = factor.getFactor().struct;
	}
	
	@Override 
	public void visit(Term_single term) {
		term.struct = term.getSignedFactor().struct;
	}
	
	@Override 
	public void visit(Term_op term) {
		if(!isEnumOrInt(term.getSignedFactor().struct) || !isEnumOrInt(term.getTerm().struct)) {
			report_error("Kod mulop operacija clanovi moraju biti intovi", term);
			term.struct = Tab.noType;
			return;
		}
		term.struct = Tab.intType;
	}
	
	@Override
	public void visit(TermMore_e term) {
	    term.struct = Tab.intType;
	}
	
	@Override
	public void visit(Aexpr expr) {
		if(expr.getTermMore() instanceof TermMore_e) {
	        expr.struct = expr.getTerm().struct;
	        return;
	    }
		if(!isEnumOrInt(expr.getTerm().struct) || !isEnumOrInt(expr.getTermMore().struct)) {
			report_error("Kod oduzimanja i sabiranja clanovi moraju biti intovi", expr);
			expr.struct = Tab.noType;
			return;
		}
		expr.struct = Tab.intType;
	}
	
	@Override
	public void visit(TermMore_op term) {
		if(!isEnumOrInt(term.getTerm().struct)) {
			report_error("Kod oduzimanja i sabiranja clanovi moraju biti intovi", term);
			term.struct = Tab.noType;
			return;
		}
		term.struct = Tab.intType;
	}
	
	@Override
	public void visit(Expr_op expr) {
		expr.struct = expr.getAexpr().struct;
	}
	
	@Override
	public void visit(Expr_cond expr) {
		if(!expr.getExpr().struct.compatibleWith(expr.getExpr1().struct)) {
			report_error("Izrazi u uslovnom izrazu moraju biti istog tipa",expr);
			expr.struct = Tab.noType;
			return;
		}
		if(!expr.getCondition().struct.equals(boolType)) {
			report_error("Uslov u uslovnom izrazu mora biti bool tipa", expr);
			expr.struct = Tab.noType;
			return;
		}
		expr.struct = expr.getExpr().struct;
	}
	
	@Override
	public void visit(ExprOptional_expr expr) {
		expr.struct = expr.getExpr().struct;	
	}
	
	@Override
	public void visit(ExprOptional_e expr) {
		expr.struct = Tab.noType;	
	}
	
	
	@Override
	public void visit(CondFact_expr expr) {
		if(!expr.getAexpr().struct.equals(boolType)) {
			report_error("CondFact mora biti bool tipa",expr);
			expr.struct = Tab.noType;
			return;
		}
		expr.struct = boolType;
	}
	
	@Override
	public void visit(CondFact_relop expr) {
		Struct t1 = expr.getAexpr().struct;
		Struct t2 = expr.getAexpr1().struct;
		
		boolean compatible = t1.compatibleWith(t2);
		
		if (!compatible) {
		    if (t1 == Tab.nullType && (t2.getKind() == Struct.Class || t2.getKind() == Struct.Array)) compatible = true;
		    if (t2 == Tab.nullType && (t1.getKind() == Struct.Class || t1.getKind() == Struct.Array)) compatible = true;
		}
		
		if(!compatible) {
			report_error("Tipovi nisu kompatabilni!",expr);
			expr.struct = Tab.noType;
			return;
		}
		if(t1.getKind()==Struct.Class || t1.getKind()==Struct.Array
				|| t2.getKind()==Struct.Class || t2.getKind()==Struct.Array
				|| t1 == Tab.nullType || t2 == Tab.nullType) {
			if(!((expr.getRelop() instanceof Relop_eq)||(expr.getRelop() instanceof Relop_neq))) {
				report_error("Uz nizove i klase moze samo != ili ==",expr);
				expr.struct = Tab.noType;
				return;
			}
		}
		expr.struct = boolType;
	}
	
	@Override
	public void visit(CondTerm_single term) {
		term.struct = term.getCondFact().struct;
	}
	
	@Override
	public void visit(CondTerm_and term) {
		if(!term.getCondTerm().struct.equals(boolType) || !term.getCondFact().struct.equals(boolType)) {
			report_error("Operandi and operacije moraju biti bool tipa",term);
			term.struct = Tab.noType;
			return;
		}
		term.struct = boolType;
	}
	
	@Override
	public void visit(Condition_single cond) {
		cond.struct = cond.getCondTerm().struct;
	}
	
	@Override
	public void visit(Condition_or cond) {
		if(!cond.getCondition().struct.equals(boolType) || !cond.getCondTerm().struct.equals(boolType)) {
			report_error("Operandi or operacije moraju biti bool tipa",cond);
			cond.struct = Tab.noType;
			return;
		}
		cond.struct = boolType;
	}
	
	@Override
	public void visit(ConditionOptional_cond cond) {
		cond.struct = cond.getCondition().struct;
	}
	
	@Override
	public void visit(ConditionOptional_e cond) {
		cond.struct = boolType;
	}
	
	
	@Override
	public void visit(ForCondStart forStart) {
		forLoopDepth++;
	}
	
	@Override
	public void visit(Statement_for stmt) {
		if(stmt.getConditionOptional().struct != boolType) {
			report_error("Uslov u for petlji mora biti tipa bool",stmt);
		}
		forLoopDepth--;
	}
	
	@Override
	public void visit(Statement_if stmt) {
		if(stmt.getCondition().struct != boolType) {
			report_error("Uslov u if grananju mora biti tipa bool",stmt);
		}
	}
	
	@Override
	public void visit(Statement_else stmt) {
		if(stmt.getCondition().struct != boolType) {
			report_error("Uslov u if/else grananju mora biti tipa bool",stmt);
		}
	}
	
	@Override
	public void visit(Statement_break breakStmt) {
		if(forLoopDepth==0 && switchDepth==0) {
			report_error("Break se moze koristiti samo u for-u ili switch-u!", breakStmt);
		}
	}
	
	@Override
	public void visit(Statement_continue continueStmt) {
		if(forLoopDepth==0) {
			report_error("Continue se moze koristiti samo u for-u!", continueStmt);
		}
	}
	
	@Override
	public void visit(Statement_return returnStmt) {
	    if(currentMethod == null) {
	        report_error("Return se moze samo nalaziti u telu metode!", returnStmt);
	        return;
	    }
	    
	    boolean hasExpr = !(returnStmt.getExprOptional() instanceof ExprOptional_e);
	    boolean isVoid = currentMethod.getType() == Tab.noType;
	    
	    if(isVoid && hasExpr) {
	        report_error("Void funkcija ne moze vratiti vrijednost: " + currentMethod.getName(), returnStmt);
	        return;
	    }
	    
	    if(!isVoid && !hasExpr) {
	        report_error("Funkcija mora vratiti vrijednost: " + currentMethod.getName(), returnStmt);
	        return;
	    }
	    
	    if(!isVoid && hasExpr) {
	        if(!isAssignableTo(returnStmt.getExprOptional().struct,currentMethod.getType())) {
	            report_error("Izraz u return-u se ne podudara sa povratnom vrednoscu funkcije " + currentMethod.getName(), returnStmt);
	        }
	    }
	    
	    returnHappened = true;
	}
	
	
	@Override
	public void visit(SwitchStart switchStart) {
		switchDepth++;
		cases.push(new HashSet<Integer>());
	}
	
	@Override
	public void visit(CaseDecl caseDecl) {
		if(cases.peek().contains(caseDecl.getCaseLabel().getN1())) {
			report_error("Vise case grana sa istom celobrojnom konstantom : " + caseDecl.getCaseLabel().getN1(), caseDecl);
			return;
		}
		cases.peek().add(caseDecl.getCaseLabel().getN1());
	}
	
	@Override
	public void visit(Statement_switch switchStmt) {
		switchDepth--;
		if(!isEnumOrInt(switchStmt.getExpr().struct)) {
			report_error("Izraz u switch-u mora biti tipa int",switchStmt);
		}
		cases.pop();
	}
	
	
	@Override
	public void visit(Statement_print stmt) {
		Struct type = stmt.getExpr().struct;
		if(!isEnumOrInt(type) && type != Tab.charType && type != boolType) {
			report_error("Neodgovarajuci tip u print-u",stmt);
		}
	}
	
	@Override
	public void visit(Statement_read stmt) {
		Obj obj = stmt.getDesignator().obj;
		Struct type = obj.getType();
		if(!isEnumOrInt(type) && type != Tab.charType && type != boolType) {
			report_error("Neodgovarajuci tip u read-u",stmt);
		}
		int kind = obj.getKind();
		if(kind != Obj.Elem && kind != Obj.Fld && kind != Obj.Var) {
			report_error("Neodgovarajuci tip u read-u",stmt);
		}
	}
	
	
	@Override
	public void visit(DesignatorStatement_assign stmt) {
		if(stmt.getDesignator().obj == Tab.noObj) return;
		
		int kind = stmt.getDesignator().obj.getKind();
		if(kind != Obj.Var && kind != Obj.Elem && kind != Obj.Fld) {
			report_error("Dodela vrednosti se moze vrsiti samo promenljivoj, elementu niza ili polju", stmt);
			return;
		}
		if(!isAssignableTo(stmt.getExpr().struct,stmt.getDesignator().obj.getType())) {
			report_error("Nisu kompatabilni tipovi za dodelu", stmt);
		}
		//ako je final u semantickoj
		/*String name = stmt.getDesignator().obj.getName();
	    if(finalVars.contains(name)) {
	        if(assignedFinals.contains(name)) {
	            report_error("Final promenljivoj " + name + " se ne moze ponovo dodeliti vrednost", stmt);
	            return;
	        }
	        assignedFinals.add(name);
	    }*/
	}
	
	@Override
	public void visit(DesignatorStatement_inc stmt) {		
		if(stmt.getDesignator().obj == Tab.noObj) return;

		int kind = stmt.getDesignator().obj.getKind();
		if(kind != Obj.Var && kind != Obj.Elem && kind != Obj.Fld) {
			report_error("Operacija ++ se moze vrsiti samo promenljivoj, elementu niza ili polju", stmt);
			return;
		}
		if(stmt.getDesignator().obj.getType() != Tab.intType) {
			report_error("Operacija ++ se moze vrsiti samo nad intovima",stmt);
		}
	}
	
	@Override
	public void visit(DesignatorStatement_dec stmt) {
		if(stmt.getDesignator().obj == Tab.noObj) return;

		int kind = stmt.getDesignator().obj.getKind();
		if(kind != Obj.Var && kind != Obj.Elem && kind != Obj.Fld) {
			report_error("Operacija -- se moze vrsiti samo promenljivoj, elementu niza ili polju", stmt);
			return;
		}
		if(stmt.getDesignator().obj.getType() != Tab.intType) {
			report_error("Operacija -- se moze vrsiti samo nad intovima",stmt);
		}
	}
	
	@Override
	public void visit(DesignatorStatement_act stmt) {
		if(stmt.getDesignator().obj == Tab.noObj) return;

		if(stmt.getDesignator().obj.getKind() != Obj.Meth) {
			report_error(stmt.getDesignator().obj.getName() + " nije funkcija", stmt);
		}
		else {
			List<Struct> fpList = new LinkedList<Struct>();
			for(Obj par : getParams(stmt.getDesignator().obj)) {
				fpList.add(par.getType());
			}
			
			ActParCounter apc = new ActParCounter();
			stmt.getActPars().traverseBottomUp(apc);
			List<Struct> apcList = apc.actParList;
			
			if(stmt.getDesignator().obj.getName().equals("chr")) {
			    if(apcList.size() != 1 || !isEnumOrInt(apcList.get(0))) {
			        report_error("chr() zahteva argument tipa int", stmt);
			    }
			} else if(stmt.getDesignator().obj.getName().equals("ord")) {
			    if(apcList.size() != 1 || apcList.get(0) != Tab.charType) {
			        report_error("ord() zahteva argument tipa char", stmt);
			    }
			} else if(stmt.getDesignator().obj.getName().equals("len")) {
			    if(apcList.size() != 1 || apcList.get(0).getKind() != Struct.Array) {
			        report_error("len() zahteva argument tipa niz", stmt);
			    }
			}else {
				if(fpList.size() != apcList.size() ) {
					report_error("Nije dobar poziv metode " + stmt.getDesignator().obj.getName(),stmt);
					return;
				}
				for(int i = 0;i<fpList.size();i++) {
					if(!isAssignableTo(apcList.get(i),fpList.get(i))) {
						report_error("Nije dobar poziv metode " + stmt.getDesignator().obj.getName(),stmt);
					}
				}
			}
		}
		report_info("Poziv funkcije " + stmt.getDesignator().obj.getName(), stmt);
	}
	
	@Override
	public void visit(DesignatorStatement_brackets stmt) {
		if(stmt.getDesignator().obj == Tab.noObj) return;

		if(stmt.getDesignator().obj.getKind() != Obj.Meth) {
			report_error(stmt.getDesignator().obj.getName() + " nije funkcija", stmt);
		}else {
			if(getParams(stmt.getDesignator().obj).size()>0) {
				report_error("Nije dobar poziv metode " + stmt.getDesignator().obj.getName(),stmt);
			}
		}
		report_info("Poziv funkcije " + stmt.getDesignator().obj.getName(), stmt);
	}
	
	public boolean passed(){
    	return !errorDetected;
    }
	
	@Override 
	public void visit(Statement_foreach stmt) {
		Obj des1 = stmt.getDesignator().obj;
		Obj des2 = stmt.getDesignator1().obj;
		
		if(des1 == Tab.noObj || des2 == Tab.noObj) {
			report_error("Losi operandi u foreachu",stmt);
			return;
		}
		
		if(des2.getType().getKind() != Struct.Array) {
			report_error("Drugi operand u foreachu mora biti niz!",stmt);
			return;
		}
		
		if(!isAssignableTo(des2.getType().getElemType(), des1.getType())) {
			report_error("Operandi niza i promenljive nisu kompatabilni!",stmt);
			return;
		}
		
	}
	
	@Override
	public void visit(Factor_unary_arr factor) {
	    Obj des = factor.getDesignator().obj;

	    if (des == Tab.noObj) {
	        factor.struct = Tab.noType;
	        return;
	    }

	    if (des.getType().getKind() != Struct.Array) {
	        report_error("Unarni operator * se moze koristiti samo nad nizom", factor);
	        factor.struct = Tab.noType;
	        return;
	    }

	    if (des.getType().getElemType() != Tab.intType) {
	        report_error("Elementi niza moraju biti tipa int", factor);
	        factor.struct = Tab.noType;
	        return;
	    }

	    factor.struct = Tab.intType;
	}
	
	
	@Override
	public void visit(Designator_super desSuper) {
	    if(currentClass == null || parentClass == null) {
	        report_error("super se moze koristiti samo u klasi koja nasledjuje drugu", desSuper);
	        desSuper.obj = Tab.noObj;
	        return;
	    }
	    
	    for(Obj mem : parentClass.getMembers()) {
	        if(mem.getName().equals(desSuper.getI1()) && mem.getKind() == Obj.Meth) {
	            desSuper.obj = mem;
	            return;
	        }
	    }
	    
	    report_error("Ne postoji metoda " + desSuper.getI1() + " u roditeljskoj klasi", desSuper);
	    desSuper.obj = Tab.noObj;
	}
	
	@Override
	public void visit(WhileCondStart ws) {
	    forLoopDepth++;
	}

	@Override
	public void visit(Statement_while stmt) {
	    if(stmt.getCondition().struct != boolType) {
	        report_error("Uslov u while petlji mora biti tipa bool", stmt);
	    }
	    forLoopDepth--;
	}
	

	@Override
	public void visit(FinalMarker fm) {
	    nextVarIsFinal = true;
	}

	@Override
	public void visit(FinalVarDeclList vdl) {
	    nextVarIsFinal = false;
	}
	
	public static int getFinalFlagAdr(String name) {
	    return finalFlagAdrs.get(name);
	}

	public static int getFinalFlagCount() {
	    return finalFlagCounter;
	}
	
	public static boolean isFinalVar(String name) {
	    return finalVars.contains(name);
	}
}