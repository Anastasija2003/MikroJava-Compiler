package rs.ac.bg.etf.pp1;

import java.io.BufferedReader;
import java.io.File;
import java.io.FileOutputStream;
import java.io.FileReader;
import java.io.IOException;
import java.io.Reader;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;

import java_cup.runtime.Symbol;

import org.apache.log4j.Logger;
import org.apache.log4j.xml.DOMConfigurator;

import rs.ac.bg.etf.pp1.ast.*;
import rs.ac.bg.etf.pp1.util.Log4JUtils;
import rs.etf.pp1.mj.runtime.*;
import rs.etf.pp1.symboltable.*;
import rs.etf.pp1.symboltable.concepts.Obj;
import rs.etf.pp1.symboltable.concepts.Scope;
import rs.etf.pp1.symboltable.concepts.Struct;
import rs.etf.pp1.symboltable.visitors.SymbolTableVisitor;

public class Compiler {

	static {
		DOMConfigurator.configure(Log4JUtils.instance().findLoggerConfigFile());
		Log4JUtils.instance().prepareLogFile(Logger.getRootLogger());
	}

	public static void main(String[] args) throws Exception {

		Logger log = Logger.getLogger(Compiler.class);

		Reader br = null;
		try {
			File sourceCode = new File("test/test303.mj");
			log.info("Compiling source file: " + sourceCode.getAbsolutePath());

			br = new BufferedReader(new FileReader(sourceCode));
			Yylex lexer = new Yylex(br);

			// formiranje AST
			MJParser p = new MJParser(lexer);
			Symbol s = p.parse();

			Program prog = (Program) (s.value);

			// ispis AST
			log.info(prog.toString(""));
			log.info("=====================================================================");

			// implementacija Tabele simbola
			Tab.init();
			Struct boolType = new Struct(Struct.Bool);
			Obj boolObj = Tab.insert(Obj.Type, "bool", boolType);
			boolObj.setAdr(-1);
			boolObj.setLevel(-1);

			Obj nullObj = Tab.insert(Obj.Con, "null", Tab.nullType);
			nullObj.setAdr(0);
			nullObj.setLevel(-1);

			// semanticka analiza
			SemAnalyzer sa = new SemAnalyzer();
			prog.traverseBottomUp(sa);

			// ispis tabele simbola
			log.info("=====================================================================");
			Tab.dump(new SafeDumpSymbolTableVisitor());

			if (!p.errorDetected && sa.passed()) {
				// generisanje koda
				File objFile = new File("test/program.obj");
				if (objFile.exists()) objFile.delete();

				CodeGenerator codeGenerator = new CodeGenerator();
				codeGenerator.setTvfStart(sa.nVars);
				prog.traverseBottomUp(codeGenerator);
				Code.dataSize = codeGenerator.getDataSize();
				Code.mainPc = codeGenerator.getMainPC();
				Code.write(new FileOutputStream(objFile));
				log.info("Parsiranje uspesno zavrseno!");
			} else {
				log.error("Parsiranje NIJE uspesno zavrseno!");
			}

		} finally {
			if (br != null)
				try {
					br.close();
				} catch (IOException e1) {
					log.error(e1.getMessage(), e1);
				}
		}
	}

	static class SafeDumpSymbolTableVisitor extends SymbolTableVisitor {

		protected StringBuilder output = new StringBuilder();
		protected final String indent = "   ";
		protected StringBuilder currentIndent = new StringBuilder();

		private final Set<Struct> activeClassStructs =
				Collections.newSetFromMap(new IdentityHashMap<Struct, Boolean>());

		protected void nextIndentationLevel() {
			currentIndent.append(indent);
		}

		protected void previousIndentationLevel() {
			if (currentIndent.length() > 0) {
				currentIndent.setLength(currentIndent.length() - indent.length());
			}
		}

		@Override
		public void visitObjNode(Obj objToVisit) {
			switch (objToVisit.getKind()) {
			case Obj.Con:
				output.append("Con ");
				break;
			case Obj.Var:
				output.append("Var ");
				break;
			case Obj.Type:
				output.append("Type ");
				break;
			case Obj.Meth:
				output.append("Meth ");
				break;
			case Obj.Fld:
				output.append("Fld ");
				break;
			case Obj.Prog:
				output.append("Prog ");
				break;
			default:
				output.append("Obj ");
				break;
			}

			output.append(objToVisit.getName());
			output.append(": ");

			if ((Obj.Var == objToVisit.getKind()) && "this".equalsIgnoreCase(objToVisit.getName())) {
				output.append("");
			} else {
				objToVisit.getType().accept(this);
			}

			output.append(", ");
			output.append(objToVisit.getAdr());
			output.append(", ");
			output.append(objToVisit.getLevel());
			output.append(" ");

			if (objToVisit.getKind() == Obj.Prog || objToVisit.getKind() == Obj.Meth) {
				output.append("\n");
				nextIndentationLevel();
			}

			for (Obj o : objToVisit.getLocalSymbols()) {
				output.append(currentIndent.toString());
				o.accept(this);
				output.append("\n");
			}

			if (objToVisit.getKind() == Obj.Prog || objToVisit.getKind() == Obj.Meth) {
				previousIndentationLevel();
			}
		}

		@Override
		public void visitScopeNode(Scope scope) {
			for (Obj o : scope.values()) {
				o.accept(this);
				output.append("\n");
			}
		}

		@Override
		public void visitStructNode(Struct structToVisit) {
			if (structToVisit == null) {
				output.append("null");
				return;
			}

			switch (structToVisit.getKind()) {
			case Struct.None:
				output.append("notype");
				break;

			case Struct.Int:
				output.append("int");
				break;

			case Struct.Char:
				output.append("char");
				break;

			case Struct.Bool:
				output.append("bool");
				break;

			case Struct.Array:
				output.append("Arr of ");
				if (structToVisit.getElemType() == null) {
					output.append("null");
				} else {
					structToVisit.getElemType().accept(this);
				}
				break;

			case Struct.Enum:
				output.append("Enum");
				if (structToVisit.getMembers() != null && !structToVisit.getMembers().isEmpty()) {
					output.append(" [");
					boolean first = true;
					for (Obj member : structToVisit.getMembers()) {
						if (!first) output.append(", ");
						output.append(member.getName());
						if (member.getKind() == Obj.Con) {
							output.append("=");
							output.append(member.getAdr());
						}
						first = false;
					}
					output.append("]");
				}
				break;

			case Struct.Class:
				if (activeClassStructs.contains(structToVisit)) {
					output.append("Class");
					break;
				}

				activeClassStructs.add(structToVisit);
				output.append("Class [");

				boolean firstMember = true;
				for (Obj obj : structToVisit.getMembers()) {
					if (!firstMember) output.append(", ");
					obj.accept(this);
					firstMember = false;
				}

				output.append("]");
				activeClassStructs.remove(structToVisit);
				break;

			default:
				output.append("unknown");
				break;
			}
		}

		@Override
		public String getOutput() {
			return output.toString();
		}
	}
}