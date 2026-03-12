package rs.ac.bg.etf.pp1;

import java.util.LinkedList;
import java.util.List;
import java.util.Stack;

import rs.ac.bg.etf.pp1.ast.*;
import rs.ac.bg.etf.pp1.ast.VisitorAdaptor;
import rs.etf.pp1.symboltable.concepts.Struct;

public class ActParCounter extends VisitorAdaptor {
	
	List<Struct> actParList;
	Stack<List<Struct>> actParLists = new Stack<List<Struct>>();
	@Override
	public void visit(ActPar actPar) {
		actParLists.peek().add(actPar.getExpr().struct);
	}
	
	@Override
	public void visit(ActParsBegin begin) {
		actParLists.push(new LinkedList<Struct>());
	}
	
	@Override
	public void visit(ActPars act) {
		actParList = actParLists.pop();
	}
}
