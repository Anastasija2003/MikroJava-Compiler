package rs.ac.bg.etf.pp1;

import java.util.HashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Stack;

import org.apache.log4j.Logger;

import rs.ac.bg.etf.pp1.ast.*;
import rs.etf.pp1.mj.runtime.Code;
import rs.etf.pp1.symboltable.Tab;
import rs.etf.pp1.symboltable.concepts.*;

public class CodeGenerator extends VisitorAdaptor {
    Logger log = Logger.getLogger(getClass());
    private int mainPC = -1;
    private static int fieldSize = 4;
    private Stack<List<Integer>> condFactAdrs = new Stack<>();
    private Stack<List<Integer>> bodyAdrs = new Stack<>();
    private Stack<Integer> elseFixups = new Stack<>();
    private Stack<Integer> forCondStartAdrs = new Stack<>();
    private Stack<Integer> forUpdateStartAdrs = new Stack<>();
    private Stack<List<Integer>> forBreakFixups = new Stack<>();
    private Stack<Integer> endTernaryExpr = new Stack<>();
    private boolean condNeedsNewLists = true;

    private Stack<Integer> prevCaseStack = new Stack<>();
    private Stack<Boolean> firstCaseStack = new Stack<>();
    private Stack<List<Integer>> switchBreakFixups = new Stack<>();
    private int totalSwitchDepth = 0;
    private Stack<Integer> switchDepthAtForStart = new Stack<>();

    private Obj currentClass = null;
    private int tvfDataIndex = 0;
    private List<Obj> classes = new LinkedList<Obj>();
    private Map<String, Integer> classTvfStart = new HashMap<>();
    private Obj currentMethodObj = null;
    private Struct currentMethodOwner = null;

    private Stack<Obj> foreachArr = new Stack<>();
    private Stack<Obj> foreachVar = new Stack<>();
    private Stack<Integer> foreachCondAdrs = new Stack<>();
    private Stack<List<Integer>> foreachEndFixups = new Stack<>();
    
    private Stack<Integer> whileCondStartAdrs = new Stack<>();
    
    private int finalFlagBase = 0;
    
    private boolean isVirtualMethod(Obj obj) {
        return obj != null && obj.getKind() == Obj.Meth && SemAnalyzer.isClassMethod(obj);
    }

    private Obj getCalledMethodFromActParsNode(SyntaxNode node) {
        SyntaxNode p = node.getParent();
        while (p != null && !(p instanceof Factor_act) && !(p instanceof DesignatorStatement_act)) {
            p = p.getParent();
        }
        if (p instanceof Factor_act) return ((Factor_act) p).getDesignator().obj;
        if (p instanceof DesignatorStatement_act) return ((DesignatorStatement_act) p).getDesignator().obj;
        return null;
    }


    public int getMainPC() {
        return this.mainPC;
    }

    private void initializeBuiltInMehtods() {
        Obj ord = Tab.find("ord");
        Obj chr = Tab.find("chr");
        ord.setAdr(Code.pc);
        chr.setAdr(Code.pc);
        Code.put(Code.enter);
        Code.put(1);
        Code.put(1);
        Code.put(Code.load_n);
        Code.put(Code.exit);
        Code.put(Code.return_);

        Obj len = Tab.find("len");
        len.setAdr(Code.pc);
        Code.put(Code.enter);
        Code.put(1);
        Code.put(1);
        Code.put(Code.load_n);
        Code.put(Code.arraylength);
        Code.put(Code.exit);
        Code.put(Code.return_);
    }

    private void makeTVF() {
        int tvfStart = SemAnalyzer.variables();
        tvfDataIndex = tvfStart;

        for (Obj classObj : classes) {
            classTvfStart.put(classObj.getName(), tvfDataIndex);

            for (Obj member : classObj.getType().getMembers()) {
                if (member.getKind() == Obj.Meth) {
                    Obj impl = SemAnalyzer.getImplementationMethod(member);

                    String name = member.getName();
                    for (int i = 0; i < name.length(); i++) {
                        Code.loadConst(name.charAt(i));
                        Code.put(Code.putstatic);
                        Code.put2(tvfDataIndex);
                        tvfDataIndex++;
                    }

                    Code.loadConst(-1);
                    Code.put(Code.putstatic);
                    Code.put2(tvfDataIndex);
                    tvfDataIndex++;

                    Code.loadConst(impl.getAdr());
                    Code.put(Code.putstatic);
                    Code.put2(tvfDataIndex);
                    tvfDataIndex++;
                }
            }

            Code.loadConst(-2);
            Code.put(Code.putstatic);
            Code.put2(tvfDataIndex);
            tvfDataIndex++;
        }
        
        finalFlagBase = tvfDataIndex;
        tvfDataIndex += SemAnalyzer.getFinalFlagCount();
    }

    private void emitVirtualCall(String methodName) {
        Code.put(Code.invokevirtual);
        for (int i = 0; i < methodName.length(); i++) {
            Code.put4(methodName.charAt(i));
        }
        Code.put4(-1);
    }

    private int returnRelOp(Relop relop) {
        if (relop instanceof Relop_eq) return Code.eq;
        else if (relop instanceof Relop_neq) return Code.ne;
        else if (relop instanceof Relop_ls) return Code.lt;
        else if (relop instanceof Relop_lseq) return Code.le;
        else if (relop instanceof Relop_gr) return Code.gt;
        else if (relop instanceof Relop_greq) return Code.ge;
        else return 0;
    }

    public void setTvfStart(int st) {
        this.tvfDataIndex = st;
    }

    public int getDataSize() {
        return this.tvfDataIndex;
    }


    @Override
    public void visit(ProgramName programName) {
        this.initializeBuiltInMehtods();
    }

    @Override
    public void visit(MethodRetName_void methDecl) {
        methDecl.obj.setAdr(Code.pc);
        if (methDecl.obj.getName().equalsIgnoreCase("main")) {
            this.mainPC = Code.pc;
            this.makeTVF();
        }
        Code.put(Code.enter);
        Code.put(methDecl.obj.getLevel());
        Code.put(methDecl.obj.getLocalSymbols().size());
        currentMethodObj = methDecl.obj;
        currentMethodOwner = SemAnalyzer.getMethodOwner(methDecl.obj);
    }

    @Override
    public void visit(MethodRetName_type methDecl) {
        methDecl.obj.setAdr(Code.pc);
        Code.put(Code.enter);
        Code.put(methDecl.obj.getLevel());
        Code.put(methDecl.obj.getLocalSymbols().size());
        currentMethodObj = methDecl.obj;
        currentMethodOwner = SemAnalyzer.getMethodOwner(methDecl.obj);
    }

    @Override
    public void visit(MethodDecl methDecl) {
        Code.put(Code.exit);
        Code.put(Code.return_);
        currentMethodObj = null;
        currentMethodOwner = null;
    }


    @Override
    public void visit(Factor_num factorNum) {
        Code.loadConst(factorNum.getN1());
    }

    @Override
    public void visit(Factor_char factorChar) {
        Code.loadConst(factorChar.getC1());
    }

    @Override
    public void visit(Factor_bool factorBool) {
        Code.loadConst(factorBool.getB1());
    }


    @Override
    public void visit(Designator_name desName) {
         if (isVirtualMethod(desName.obj)) {
            SyntaxNode p = desName.getParent();
            if (p instanceof Factor_act || p instanceof Factor_brackets
                    || p instanceof DesignatorStatement_act || p instanceof DesignatorStatement_brackets) {
                Code.put(Code.load_n + 0);
            }
            return;
        }

        if (desName.obj.getKind() == Obj.Fld) {
            Code.put(Code.load_n + 0);

            SyntaxNode parent = desName.getParent();
            if (parent instanceof Designator_array || parent instanceof Designator_length
                    || parent instanceof Designator_ident) {
                Code.load(desName.obj);
            }
            return;
        }

        if (desName.obj.getKind() == Obj.Meth || desName.obj.getKind() == Obj.Type) {
            return;
        }

        Code.load(desName.obj);
    }

    @Override
    public void visit(Designator_ident di) {
        // objekat vec na steku
    }

    @Override
    public void visit(Designator_array da) {
        SyntaxNode parent = da.getParent();

        if (parent instanceof Designator_ident || parent instanceof Designator_array
                || parent instanceof Designator_length) {
            Code.load(da.obj);
        }
    }


    @Override
    public void visit(Factor_d factor) {
        Obj obj = factor.getDesignator().obj;
        if (factor.getDesignator() instanceof Designator_length) {
            Code.put(Code.arraylength);
        } else if (factor.getDesignator() instanceof Designator_ident) {
            Designator_ident di = (Designator_ident) factor.getDesignator();
            if (di.getDesignator().obj.getType().getKind() == Struct.Enum) {
                Code.loadConst(obj.getAdr());
            } else {
                Code.load(obj); 
            }
        } else if (obj.getKind() == Obj.Fld) {
            Code.load(obj); 
        } else if (obj.getKind() == Obj.Elem) {
            Code.load(obj);
        }
    }

    @Override
    public void visit(Factor_brackets factor) {

        Obj m = factor.getDesignator().obj;
    	if(factor.getDesignator() instanceof Designator_super) {
    	    Obj impl = SemAnalyzer.getImplementationMethod(m);
    	    Code.put(Code.call);
    	    Code.put2(impl.getAdr() - Code.pc + 1);
    	}
    	else if (isVirtualMethod(m)) {
            Code.put(Code.dup);
            Code.put(Code.getfield);
            Code.put2(0);
            emitVirtualCall(m.getName());
        } else {
            Code.put(Code.call);
            Code.put2(m.getAdr() - Code.pc + 1);
        }
    }

    @Override
    public void visit(Factor_act factor) {
        Obj m = factor.getDesignator().obj;
        if(factor.getDesignator() instanceof Designator_super) {
    	    Obj impl = SemAnalyzer.getImplementationMethod(m);
    	    Code.put(Code.call);
    	    Code.put2(impl.getAdr() - Code.pc + 1);
    	}
    	else if (isVirtualMethod(m)) {
            Code.put(Code.getfield);
            Code.put2(0);
            emitVirtualCall(m.getName());
        } else {
            Code.put(Code.call);
            Code.put2(m.getAdr() - Code.pc + 1);
        }
    }

    @Override
    public void visit(Factor_new factor) {
        Code.put(Code.new_);
        Code.put2(fieldSize * (factor.struct.getNumberOfFields() + 1));
        Code.put(Code.dup);
        Integer start = classTvfStart.get(factor.getType().getI1());
        if (start == null) {
            throw new RuntimeException("Nema TVF start za klasu " + factor.getType().getI1());
        }
        Code.loadConst(start);
        Code.put(Code.putfield);
        Code.put2(0);
    }

    @Override
    public void visit(Factor_newexpr factor) {
        Code.put(Code.newarray);
        if (factor.struct.getElemType().getKind() == Struct.Char) Code.put(0);
        else Code.put(1);
    }


    @Override
    public void visit(DesignatorStatement_assign designator) {
        Obj obj = designator.getDesignator().obj;
        String name = obj.getName();
        
        if(SemAnalyzer.isFinalVar(name)) {
            int flagAdr = finalFlagBase + SemAnalyzer.getFinalFlagAdr(name);
            Code.put(Code.getstatic);
            Code.put2(flagAdr);
            Code.loadConst(0);
            Code.putFalseJump(Code.ne, 0);
            int okJump = Code.pc - 2;
            Code.put(Code.trap);
            Code.put(1);
            Code.fixup(okJump);
            Code.loadConst(1);
            Code.put(Code.putstatic);
            Code.put2(flagAdr);
        }
        if (obj.getKind() == Obj.Var) {
            Code.store(obj);
            Code.put(Code.pop);
        } else {
            Code.store(obj);
        }
    }

    @Override
    public void visit(DesignatorStatement_act designator) {
        Obj m = designator.getDesignator().obj;
        if(designator.getDesignator() instanceof Designator_super) {
    	    Obj impl = SemAnalyzer.getImplementationMethod(m);
    	    Code.put(Code.call);
    	    Code.put2(impl.getAdr() - Code.pc + 1);
    	}
    	else if (isVirtualMethod(m)) {
            Code.put(Code.getfield);
            Code.put2(0);
            emitVirtualCall(m.getName());
        } else {
            Code.put(Code.call);
            Code.put2(m.getAdr() - Code.pc + 1);
        }
        if (designator.getDesignator().obj.getType() != Tab.noType) {
            Code.put(Code.pop);
        }
    }

    @Override
    public void visit(DesignatorStatement_brackets designator) {
        Obj m = designator.getDesignator().obj;
        if(designator.getDesignator() instanceof Designator_super) {
    	    Obj impl = SemAnalyzer.getImplementationMethod(m);
    	    Code.put(Code.call);
    	    Code.put2(impl.getAdr() - Code.pc + 1);
    	}
    	else if (isVirtualMethod(m)) {
            Code.put(Code.dup);
            Code.put(Code.getfield);
            Code.put2(0);
            emitVirtualCall(m.getName());
        } else {
            Code.put(Code.call);
            Code.put2(m.getAdr() - Code.pc + 1);
        }
        if (designator.getDesignator().obj.getType() != Tab.noType) {
            Code.put(Code.pop);
        }
    }

    @Override
    public void visit(DesignatorStatement_inc designator) {
        Obj obj = designator.getDesignator().obj;
        if (obj.getKind() == Obj.Elem) {
            Code.put(Code.dup2);
            Code.load(obj);
            Code.loadConst(1);
            Code.put(Code.add);
            Code.store(obj);
        } else if (obj.getKind() == Obj.Fld) {
            Code.put(Code.dup);
            Code.load(obj);
            Code.loadConst(1);
            Code.put(Code.add);
            Code.store(obj);
        } else {
            Code.loadConst(1);
            Code.put(Code.add);
            Code.store(obj);
        }
    }

    @Override
    public void visit(DesignatorStatement_dec designator) {
        Obj obj = designator.getDesignator().obj;
        if (obj.getKind() == Obj.Elem) {
            Code.put(Code.dup2);
            Code.load(obj);
            Code.loadConst(1);
            Code.put(Code.sub);
            Code.store(obj);
        } else if (obj.getKind() == Obj.Fld) {
            Code.put(Code.dup);
            Code.load(obj);
            Code.loadConst(1);
            Code.put(Code.sub);
            Code.store(obj);
        } else {
            Code.loadConst(1);
            Code.put(Code.sub);
            Code.store(obj);
        }
    }


    @Override
    public void visit(SignedFactor factor) {
        if (factor.getSign() instanceof Sign_neg) {
            Code.put(Code.neg);
        }
    }

    @Override
    public void visit(Term_op term) {
        if (term.getMulop() instanceof Mulop_mul) Code.put(Code.mul);
        else if (term.getMulop() instanceof Mulop_div) Code.put(Code.div);
        else if (term.getMulop() instanceof Mulop_mod) Code.put(Code.rem);
    }

    @Override
    public void visit(TermMore_op term) {
        if (term.getAddop() instanceof Addop_plus) Code.put(Code.add);
        else if (term.getAddop() instanceof Addop_minus) Code.put(Code.sub);
    }


    @Override
    public void visit(Statement_print stmt) {
        if (stmt.getPrintParam() instanceof PrintParam_comma) {
            Code.loadConst(((PrintParam_comma) stmt.getPrintParam()).getN1());
        } else {
            Code.loadConst(0);
        }
        if (stmt.getExpr().struct.getKind() == Struct.Char) {
            Code.put(Code.bprint);
        } else {
            Code.put(Code.print);
        }
    }

    @Override
    public void visit(Statement_read stmt) {
        Obj desObj = stmt.getDesignator().obj;
        if (desObj.getKind() == Obj.Var) {
            Code.put(Code.pop);
        }
        if (desObj.getType() == Tab.charType) {
            Code.put(Code.bread);
        } else {
            Code.put(Code.read);
        }
        Code.store(desObj);
    }


    @Override
    public void visit(Statement_return stmt) {
        for (int i = 0; i < totalSwitchDepth; i++) {
            Code.put(Code.pop);
        }
        Code.put(Code.exit);
        Code.put(Code.return_);
    }


    @Override
    public void visit(ConditionStart start) {
        condFactAdrs.push(new LinkedList<>());
        bodyAdrs.push(new LinkedList<>());
        condNeedsNewLists = false;
    }

    @Override
    public void visit(CondFact_relop cond) {
        Code.putFalseJump(returnRelOp(cond.getRelop()), 0);
        if (condNeedsNewLists) {
            condFactAdrs.push(new LinkedList<>());
            bodyAdrs.push(new LinkedList<>());
            condNeedsNewLists = false;
        }
        condFactAdrs.peek().add(Code.pc - 2);
    }

    @Override
    public void visit(CondFact_expr cond) {
        Code.loadConst(0);
        Code.putFalseJump(Code.ne, 0);
        if (condNeedsNewLists) {
            condFactAdrs.push(new LinkedList<>());
            bodyAdrs.push(new LinkedList<>());
            condNeedsNewLists = false;
        }
        condFactAdrs.peek().add(Code.pc - 2);
    }

    @Override
    public void visit(OrMarker or) {
        Code.putJump(0);
        bodyAdrs.peek().add(Code.pc - 2);
        List<Integer> list = condFactAdrs.peek();
        for (int addr : list) {
            Code.fixup(addr);
        }
        list.clear();
    }

    @Override
    public void visit(IfMarker marker) {
        for (int addr : bodyAdrs.peek()) {
            Code.fixup(addr);
        }
        condNeedsNewLists = true;
    }

    @Override
    public void visit(ElseMarker marker) {
        Code.putJump(0);
        elseFixups.push(Code.pc - 2);
        List<Integer> list = condFactAdrs.peek();
        for (int addr : list) {
            Code.fixup(addr);
        }
        list.clear();
        condNeedsNewLists = true;
    }

    @Override
    public void visit(Statement_else stmt) {
        Code.fixup(elseFixups.pop());
        condFactAdrs.pop();
        bodyAdrs.pop();
    }

    @Override
    public void visit(Statement_if stmt) {
        for (int addr : condFactAdrs.peek()) {
            Code.fixup(addr);
        }
        condFactAdrs.pop();
        bodyAdrs.pop();
    }


    @Override
    public void visit(ForCondStart cond) {
        condFactAdrs.push(new LinkedList<>());
        bodyAdrs.push(new LinkedList<>());
        forBreakFixups.push(new LinkedList<>());
        forCondStartAdrs.push(Code.pc);
        switchDepthAtForStart.push(totalSwitchDepth);
        condNeedsNewLists = false;
    }

    @Override
    public void visit(ForCondEnd cond) {
        Code.putJump(0);
        bodyAdrs.peek().add(Code.pc - 2);
        condNeedsNewLists = true;
    }

    @Override
    public void visit(ForUpdateStart cond) {
        forUpdateStartAdrs.push(Code.pc);
    }

    @Override
    public void visit(ForUpdateEnd cond) {
        Code.putJump(forCondStartAdrs.pop());
        for (int addr : bodyAdrs.peek()) {
            Code.fixup(addr);
        }
    }

    @Override
    public void visit(Statement_for stmt) {
        Code.putJump(forUpdateStartAdrs.pop());
        for (int addr : condFactAdrs.peek()) {
            Code.fixup(addr);
        }
        for (int addr : forBreakFixups.peek()) {
            Code.fixup(addr);
        }
        condFactAdrs.pop();
        bodyAdrs.pop();
        forBreakFixups.pop();
        switchDepthAtForStart.pop();
    }

    @Override
    public void visit(Statement_continue stmt) {
        int switchesInThisFor = totalSwitchDepth - switchDepthAtForStart.peek();
        for (int i = 0; i < switchesInThisFor; i++) {
            Code.put(Code.pop);
        }
        Code.putJump(forUpdateStartAdrs.peek());
    }

    @Override
    public void visit(Statement_break stmt) {
        if (!switchBreakFixups.isEmpty()) {
            Code.putJump(0);
            switchBreakFixups.peek().add(Code.pc - 2);
        } else {
            Code.putJump(0);
            forBreakFixups.peek().add(Code.pc - 2);
        }
    }


    @Override
    public void visit(StartExprOne expr) {
        for (int addr : bodyAdrs.peek()) {
            Code.fixup(addr);
        }
        condNeedsNewLists = true;
    }

    @Override
    public void visit(StartExprTwo expr) {
        Code.putJump(0);
        endTernaryExpr.push(Code.pc - 2);
        for (int addr : condFactAdrs.peek()) {
            Code.fixup(addr);
        }
        condNeedsNewLists = true;
    }

    @Override
    public void visit(Expr_cond cond) {
        Code.fixup(endTernaryExpr.pop());
        condFactAdrs.pop();
        bodyAdrs.pop();
    }


    @Override
    public void visit(SwitchStart sw) {
        switchBreakFixups.push(new LinkedList<>());
        prevCaseStack.push(-1);
        firstCaseStack.push(true);
        totalSwitchDepth++;
    }

    @Override
    public void visit(CaseLabel label) {
        int prevCase = prevCaseStack.pop();
        boolean firstCase = firstCaseStack.pop();

        int fallThroughAddr = -1;

        if (!firstCase) {
            Code.putJump(0);
            fallThroughAddr = Code.pc - 2;
        }

        if (prevCase != -1) Code.fixup(prevCase);

        Code.put(Code.dup);
        Code.loadConst(label.getN1());
        Code.putFalseJump(Code.eq, 0);
        prevCaseStack.push(Code.pc - 2);

        if (fallThroughAddr != -1) Code.fixup(fallThroughAddr);

        firstCaseStack.push(false);
    }
    
    @Override 
    public void visit(DefaultStart dflt) {
    	int prevCase = prevCaseStack.pop();
    	if (prevCase != -1) Code.fixup(prevCase);
    	prevCaseStack.push(-1);
    }
    
    @Override
    public void visit(Statement_switch stmt) {
        int prevCase = prevCaseStack.pop();
        firstCaseStack.pop();

        if (prevCase != -1) Code.fixup(prevCase);

        for (int addr : switchBreakFixups.peek()) {
            Code.fixup(addr);
        }
        switchBreakFixups.pop();

        Code.put(Code.pop);
        totalSwitchDepth--;
    }


    @Override
    public void visit(ClassName className) {
        currentClass = className.obj;
    }

    @Override
    public void visit(AbstractClassName className) {
        currentClass = className.obj;
    }

    @Override
    public void visit(ClassDecl classDecl) {
        if (currentClass != null) {
            classes.add(currentClass);
        }
        currentClass = null;
    }

    @Override
    public void visit(AbstractClassDecl classDecl) {
        currentClass = null;
    }


    @Override
    public void visit(ActParsBegin b) {
        Obj m = getCalledMethodFromActParsNode(b);
        if (isVirtualMethod(m)) {
            Code.put(Code.dup);
        }
    }

    @Override
    public void visit(ActPar par) {
        Obj m = getCalledMethodFromActParsNode(par);
        if (isVirtualMethod(m)) {
            Code.put(Code.dup_x1);
            Code.put(Code.pop);
        }
    }
    
    @Override
    public void visit(ForEachSep sep) {
        Code.put(Code.pop);
    }
    
    @Override
    public void visit(ForEachBody body) {
        Statement_foreach parent = (Statement_foreach) body.getParent();
        Obj arrObj = parent.getDesignator1().obj;
        Obj varObj = parent.getDesignator().obj;
        foreachArr.push(arrObj);
        foreachVar.push(varObj);
        foreachEndFixups.push(new LinkedList<>());
        
        Code.put(Code.pop);             
        Code.loadConst(0);               
        
        foreachCondAdrs.push(Code.pc);
        Code.put(Code.dup);
        Code.load(arrObj);
        Code.put(Code.arraylength);
        Code.putFalseJump(Code.lt, 0);
        foreachEndFixups.peek().add(Code.pc - 2);
        
        Code.put(Code.dup);
        Code.load(arrObj);
        Code.put(Code.dup_x1);
        Code.put(Code.pop);
        Code.put(Code.aload);
        Code.store(varObj);
    }

    @Override
    public void visit(Statement_foreach stmt) {
        Code.loadConst(1);
        Code.put(Code.add);    
        
        Code.putJump(foreachCondAdrs.pop());
        
        for(int addr : foreachEndFixups.peek()) {
            Code.fixup(addr);
        }
        foreachEndFixups.pop();
        
        Code.put(Code.pop);
        
        foreachArr.pop();
        foreachVar.pop();
    }
    
    @Override
    public void visit(Factor_unary_arr factor) {
        Obj arrObj = factor.getDesignator().obj;

        Code.put(Code.arraylength);
        Code.loadConst(0);
        Code.putFalseJump(Code.eq, 0);
        int ok = Code.pc - 2;

        Code.put(Code.trap);
        Code.put(1);

        Code.fixup(ok);

        Code.loadConst(1);

        Code.load(arrObj);
        Code.loadConst(0);
        Code.put(Code.aload);

        //[i, max]

        int loopStart = Code.pc;

        Code.put(Code.dup2);             // [i,max,i,max]
        Code.put(Code.pop);              // [i,max,i]
        Code.load(arrObj);               // [i,max,i,arr]
        Code.put(Code.arraylength);      // [i,max,i,len]
        Code.putFalseJump(Code.lt, 0); 
        int end = Code.pc - 2;
        
        Code.put(Code.dup2);             // [i,max,i,max]
        Code.put(Code.dup_x1);           // [i,max,max,i,max]
        Code.put(Code.pop);              // [i,max,max,i]

        Code.load(arrObj);               // [i,max,max,i,arr]
        Code.put(Code.dup_x1);           // [i,max,max,arr,i,arr]
        Code.put(Code.pop);              // [i,max,max,arr,i]

        Code.put(Code.aload);            // [i,max,max,arr[i]]

        Code.putFalseJump(Code.lt, 0);
        int skipUpdate = Code.pc - 2;
        
        Code.put(Code.pop);              
        Code.put(Code.dup);              // [i,i]
        Code.load(arrObj);               // [i,i,arr]
        Code.put(Code.dup_x1);           // [i,arr,i,arr]
        Code.put(Code.pop);              // [i,arr,i]
        Code.put(Code.aload);            // [i,arr[i]]  == [i,newMax]

        Code.fixup(skipUpdate);

        Code.put(Code.dup_x1);           // [max,i,max]
        Code.put(Code.pop);              // [max,i]
        Code.loadConst(1);               // [max,i,1]
        Code.put(Code.add);              // [max,i+1]
        Code.put(Code.dup_x1);           // [i+1,max,i+1]
        Code.put(Code.pop);              // [i+1,max]

        Code.putJump(loopStart);

        Code.fixup(end);

        Code.put(Code.dup_x1);
        Code.put(Code.pop);
        Code.put(Code.pop);
    }
    
    @Override
    public void visit(WhileCondStart ws) {
        whileCondStartAdrs.push(Code.pc);
        forBreakFixups.push(new LinkedList<>());
        forUpdateStartAdrs.push(Code.pc);
        switchDepthAtForStart.push(totalSwitchDepth);
    }
    
    @Override
    public void visit(Statement_while stmt) {
        Code.putJump(whileCondStartAdrs.pop());
        for(int addr : condFactAdrs.peek()) {
            Code.fixup(addr);
        }
        for(int addr : forBreakFixups.peek()) {
            Code.fixup(addr);
        }
        condFactAdrs.pop();
        bodyAdrs.pop();
        forBreakFixups.pop();
        forUpdateStartAdrs.pop();
        switchDepthAtForStart.pop();
    }
}