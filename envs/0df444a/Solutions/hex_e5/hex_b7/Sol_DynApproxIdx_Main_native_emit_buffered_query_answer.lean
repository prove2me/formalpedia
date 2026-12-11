-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_buffered_query_answer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:51.818845+00:00
-- url     : https://prove2.me/submissions/08c9c057-ca39-4098-a33b-d20d3f3be622

import Definitions.hex_a5.hex_92.Def_DynApproxIdx_Main_NativeEmitQueryBuffer

open DynApproxIdx.Main DynApproxIdx.Main.NativeEmitQueryBuffer DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem regSmall {R i v : ℕ} {u : NatState} (idx : i < 64) (fit : v < R) (atI : u.mem i=v) :
    (reg i).small R u.mem := ⟨Or.inl idx,atI.symm ▸ fit⟩
private theorem preserveReg (s : NatState) (p v j : ℕ) (ne : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne ne]

private theorem emitFrom {R q : ℕ} (out : List ℕ) (j left : ℕ) (u : NatState) (low : 128≤q) (cap : q+40+out.length<R)
    (endAt : j+left=out.length) (cursor : u.mem 7=j) (count : u.mem 6=out.length) (ptr : u.mem 37=q)
    (atBuf : NativeApproximateWindow.buffer u.mem (q+40) out) (small : ∀p∈out,p<R) :
    ∃d,BEval R loop u (3*left+1) d ∧ d.input=u.input ∧ d.output=u.output++out.drop j ∧
      ∀l,l≠7 → d.mem l=u.mem l := by
  induction left generalizing j u with
  | zero =>
    have eq : j=out.length := by omega
    have chk : (reg 7).small R u.mem ∧ (reg 6).small R u.mem :=
      ⟨regSmall (by decide) (by omega) cursor,regSmall (by decide) (by omega) count⟩
    have stop : (reg 6).eval u.mem ≤ (reg 7).eval u.mem := by change u.mem 6≤u.mem 7;omega
    exact ⟨u,.stop chk stop,rfl,by rw [eq,List.drop_length,List.append_nil],fun _ _=>rfl⟩
  | succ left ih =>
    have jFit : j < out.length := by omega
    let x:=out[j]
    have readAt : u.mem (q+40+j)=x := atBuf ⟨j,jFit⟩
    have xFit : x<R := small _ (List.getElem_mem ..)
    have current : (reg 7).small R u.mem := regSmall (by decide) (by omega) cursor
    have size : (reg 6).small R u.mem := regSmall (by decide) (by omega) count
    have base : (reg 37+40+reg 7 : Expr).small R u.mem :=
      ⟨⟨regSmall (by decide) (by omega) ptr,by change 40<R;omega⟩,current⟩
    have addr : (reg 37+40+reg 7 : Expr).eval u.mem=q+40+j := by change u.mem 37+40+u.mem 7=_;rw [ptr,cursor]
    have elem : element.small R u.mem := by
      change (Expr.load (reg 37+40+reg 7)).small R u.mem
      refine ⟨base,?_⟩
      rw [addr,readAt]
      exact ⟨Or.inr (by omega),xFit⟩
    let v : NatState:={u with output:=u.output++[x]}
    have eval : element.eval u.mem=x := by change u.mem ((reg 37+40+reg 7 : Expr).eval u.mem)=x;rw [addr,readAt]
    have write : BEval R (.write element) u 1 v := by
      change BEval R _ u 1 {u with output:=u.output++[x]}
      rw [←eval]
      exact .write elem
    let w:=v.put 7 (j+1)
    have inc : BEval R (.set 7 (reg 7+1)) v 1 w := by
      have e : (reg 7+1 : Expr).eval v.mem=j+1 := by change u.mem 7+1=j+1;rw [cursor]
      change BEval R _ v 1 (v.put 7 (j+1))
      rw [←e]
      exact .set ⟨current,by change 1<R;omega⟩
    have before (l : ℕ) (off : l≠7) : w.mem l=u.mem l := preserveReg _ _ _ l off
    have rest : NativeApproximateWindow.buffer w.mem (q+40) out := by
      intro i
      rw [before _ (by have := i.val;omega)]
      exact atBuf i
    obtain ⟨d,tr,di,doo,frame⟩:=ih (j+1) w (by omega) (by simp [w,NatState.put]) ((before _ (by decide)).trans count)
      ((before _ (by decide)).trans ptr) rest
    have check : (reg 7).eval u.mem < (reg 6).eval u.mem := by change u.mem 7 < u.mem 6;omega
    have whole : BEval R loop u (1+2+(3*left+1)) d := .more ⟨current,size⟩ check (.seq write inc) tr
    refine ⟨d,by simpa only [show 1+2+(3*left+1)=3*(left+1)+1 by omega] using whole,di,?_,?_⟩
    · change d.output=(u.output++[x])++out.drop (j+1) at doo
      rw [doo,List.append_assoc,List.drop_eq_getElem_cons jFit]
      rfl
    · intro l no
      exact (frame _ no).trans (before _ no)

private theorem clampRun {R : ℕ} (out : List ℕ) (all : Bool) (s : NatState) (fits : out.length+1<R)
    (count : s.mem 6=out.length) :
    ∃ (c : ℕ) (u : NatState),c≤2 ∧ BEval R (clamp all) s c u ∧ u.mem 6=(chosen all out).length ∧
      u.input=s.input ∧ u.output=s.output ∧ (∀j,j≠6 → u.mem j=s.mem j) := by
  cases all with
  | true => exact ⟨0,s,by decide,.skip _,count,rfl,rfl,fun _ _=>rfl⟩
  | false =>
    have sh : (1 : Expr).small R s.mem ∧ (reg 6).small R s.mem :=
      ⟨by change 1<R;omega,regSmall (by decide) (by omega) count⟩
    have n : (chosen false out).length=min 1 out.length := by simp [chosen]
    by_cases long : 1<out.length
    · have yes : (1 : Expr).eval s.mem < (reg 6).eval s.mem := by change 1 < s.mem 6;omega
      refine ⟨2,s.put 6 1,le_rfl,.yes sh yes (.set sh.1),?_,rfl,rfl,preserveReg s 6 1⟩
      simp [NatState.put,n,Nat.min_eq_left (by omega : 1 ≤ out.length)]
    · have no : (reg 6).eval s.mem ≤ (1 : Expr).eval s.mem := by change s.mem 6≤1;omega
      exact ⟨1,s,by decide,.no sh no (.skip _),by rw [n,Nat.min_eq_right (by omega)];exact count,
        rfl,rfl,fun _ _=>rfl⟩

theorem solution : NativeEmitQueryBuffer.Spec := by
  constructor
  · intro R q out all s ready
    obtain ⟨low,cap,buf,ptr,count,small⟩:=ready
    let t:=s.put 7 0
    have begin : BEval R (.set 7 0) s 1 t := .set (by change 0<R;omega)
    obtain ⟨c,u,cb,prepare,limit,ui,uo,heapU⟩:=clampRun (R:=R) out all t (by omega)
      ((preserveReg _ _ _ _ (by decide)).trans count)
    let selected:=chosen all out
    have isPrefix : selected <+: out := by cases all <;> simp [selected,chosen,List.take_prefix]
    have bound : selected.length≤out.length := List.IsPrefix.length_le isPrefix
    have bufU : NativeApproximateWindow.buffer u.mem (q+40) selected := by
      intro i
      have fit : i.val<out.length := i.isLt.trans_le bound
      rw [heapU _ (by omega),preserveReg _ _ _ _ (by omega)]
      have value := buf ⟨i.val,fit⟩
      change s.mem (q+40+i.val)=selected[i.val]
      rw [value]
      exact (isPrefix.getElem i.isLt).symm
    obtain ⟨d,done,di,doo,heapD⟩:=emitFrom selected 0 selected.length u low (by omega) (by omega)
      ((heapU _ (by decide)).trans (by simp [t,NatState.put])) limit
      ((heapU _ (by decide)).trans ((preserveReg _ _ _ _ (by decide)).trans ptr)) bufU
      (fun p h=>small _ (isPrefix.subset h))
    refine ⟨1+(c+(3*selected.length+1)),d,by change _≤3*selected.length+4;omega,.seq begin (.seq prepare done),di.trans ui,?_,?_⟩
    · rw [doo,uo,List.drop_zero]
      rfl
    · intro p no6 no7
      exact (heapD _ no7).trans ((heapU _ no6).trans (preserveReg _ _ _ _ no7))
  · intro all
    cases all <;> dsimp [program,clamp,loop,step,element,Cmd.room,Expr.need] <;> decide
