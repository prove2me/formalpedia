-- Prove2me | solution 1 for DynApproxIdx.Main.native_disjoint_range_table_execution
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:17:18.415095+00:00
-- url     : https://prove2.me/submissions/4863021e-2bec-4ef9-8755-8c443acb7326

import Definitions.hex_a0.hex_0a.Def_DynApproxIdx_Main_RangeTableArenas
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas
set_option maxHeartbeats 1500000
private theorem addrHigh {e:Expr} (h:addressForm e=true) (m:ℕ→ℕ):128 ≤ e.eval m:=by
  cases e with
  | bin op a b =>
    cases op <;> try contradiction
    cases a <;> try contradiction
    rename_i n
    change decide (128 ≤ n)=true at h
    change 128 ≤ n+b.eval m
    have :=of_decide_eq_true h;omega
  | _ => contradiction
private theorem cellHigh (base bank a:ℕ):128 ≤ cell base bank a:=by unfold cell;omega
private theorem inject {base bank a b:ℕ} : cell base bank a=cell base bank b ↔ a=b:=by simp [cell,Nat.pair_eq_pair]
private theorem evalIndex {base bank R:ℕ} {e:Expr} {s t:NatState} (ctx:Image base bank s t)
    (bnd:base<R) (slot:bank<R) (hr:128<R) (safe:e.small R t.mem):
    (index e).eval t.mem=cell base bank (e.eval t.mem) ∧ (index e).small R t.mem:=by
  constructor
  · simp [index,Expr.eval,Op.nat,ctx.baseReg,ctx.bankReg,cell]
  · change ((_ ∧ _) ∧ _) ∧ (_ ∧ _) ∧ _
    exact ⟨⟨⟨Or.inl (by decide),ctx.baseReg ▸ bnd⟩,hr⟩,⟨Or.inl (by decide),ctx.bankReg ▸ slot⟩,safe⟩
private theorem translatedValue {base bank R:ℕ} (e:Expr) {s t:NatState} (ctx:Image base bank s t)
    (bnd:base<R) (slot:bank<R) (hr:128<R) (good:separated e=true) (sm:e.small R s.mem):
    (embed e).eval t.mem=e.eval s.mem ∧ (embed e).small R t.mem:=by
  induction e with
  | lit n=>exact ⟨rfl,sm⟩
  | reg r=>
    have h:r<58:=by simpa [separated] using good
    have eq:=ctx.reg r h
    exact ⟨eq,sm.1,eq ▸ sm.2⟩
  | bin op a b ia ib=>
    obtain ⟨aok,bok⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨ea,sa⟩:=ia aok sm.1
    obtain ⟨eb,sb⟩:=ib bok sm.2
    exact ⟨congrArg₂ op.nat ea eb,sa,sb⟩
  | load a ia=>
    obtain ⟨heap,sep⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨ea,sa⟩:=ia sep sm.1
    obtain ⟨indexEq,indexFit⟩:=evalIndex ctx bnd slot hr sa
    rw [ea] at indexEq
    have high:=addrHigh heap s.mem
    have word:=ctx.heap _ high
    change t.mem ((index (embed a)).eval t.mem)=s.mem (a.eval s.mem) ∧ _
    refine ⟨indexEq ▸ word,indexFit,Or.inr (indexEq ▸ cellHigh ..),?_⟩
    rw [indexEq,word];exact sm.2.2
private theorem writeReg {s t:NatState} {base bank r v:ℕ} (img:Image base bank s t) (rr:r<58):
    Image base bank (s.put r v) (t.put r v) ∧ ∀j,Untouched base bank j → (t.put r v).mem j=t.mem j:=by
  have other {i} (h:i≠r):(t.put r v).mem i=t.mem i:=by simp [NatState.put,Function.update_of_ne h]
  refine ⟨⟨img.input,img.output,(other (by omega)).trans img.baseReg,(other (by omega)).trans img.bankReg,?_,?_⟩,fun i h=>other (by have :=h.1;omega)⟩
  · intro j hj;by_cases eq:j=r
    · simp [NatState.put,eq]
    · simp [NatState.put,Function.update_of_ne eq,img.reg _ hj]
  · intro a ha
    have high:=cellHigh base bank a
    simp [NatState.put,Function.update_of_ne (show cell base bank a≠r by omega),Function.update_of_ne (show a≠r by omega),img.heap a ha]
private theorem writeHeap {s t:NatState} {base bank a v:ℕ} (img:Image base bank s t) (high:128 ≤ a) :
    Image base bank (s.put a v) (t.put (cell base bank a) v) ∧
      ∀j,Untouched base bank j → (t.put (cell base bank a) v).mem j=t.mem j:=by
  let ptr:=cell base bank a
  have ext:128 ≤ ptr:=cellHigh .. 
  have other {i} (h:i≠ptr):(t.put ptr v).mem i=t.mem i:=by simp [NatState.put,Function.update_of_ne h]
  refine ⟨⟨img.input,img.output,(other (by omega)).trans img.baseReg,(other (by omega)).trans img.bankReg,?_,?_⟩,fun j h=>other (h.2 a high)⟩
  · intro j hj
    rw [other (by omega)]
    simp [NatState.put,Function.update_of_ne (by omega : j≠a),img.reg j hj]
  · intro i hi
    by_cases q:i=a
    · simp [q,NatState.put]
    · have ne:cell base bank i≠ptr:=fun eq=>q (inject.mp eq)
      rw [other ne]
      simp [NatState.put,Function.update_of_ne q,img.heap i hi]
private theorem embedRun {base bank R:ℕ} (bnd:base<R) (slot:bank<R) (hr:128<R)
    {c:Cmd} {s u:NatState} {n:ℕ} (trace:BEval R c s n u) (ok:permits c=true)
    (t:NatState) (img:Image base bank s t) :
    ∃v,BEval R (embedCmd c) t n v ∧ Image base bank u v ∧ ∀j,Untouched base bank j → v.mem j=t.mem j:=by
  induction trace generalizing t with
  | skip s=>exact ⟨t,.skip _,img,by simp⟩
  | @set r e s sm=>
    obtain ⟨rr,es⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨eq,h⟩:=translatedValue e img bnd slot hr es sm
    obtain ⟨rep,frame⟩:=writeReg (v:=e.eval s.mem) img (of_decide_eq_true rr)
    refine ⟨_,?_,rep,frame⟩;rw [←eq];exact .set h
  | @store a e s sa _ se=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨ea,fa⟩:=translatedValue a img bnd slot hr ok.1.2 sa
    obtain ⟨ee,fe⟩:=translatedValue e img bnd slot hr ok.2 se
    obtain ⟨idx,fit⟩:=evalIndex img bnd slot hr fa
    rw [ea] at idx
    have g:=addrHigh ok.1.1 s.mem
    obtain ⟨rep,frame⟩:=writeHeap (v:=e.eval s.mem) img g
    refine ⟨_,?_,rep,frame⟩
    rw [←idx,←ee];exact .store fit (Or.inr (idx ▸ cellHigh ..)) fe
  | @read r s x xs input bound=>
    have rr:r<58:=by simpa [permits] using ok
    obtain ⟨rep,frame⟩:=writeReg (v:=x) img rr
    refine ⟨{(t.put r x) with input:=xs},.read (img.input.trans input) bound,⟨rfl,rep.output,rep.baseReg,rep.bankReg,rep.reg,rep.heap⟩,frame⟩
  | @write e s sm=>
    obtain ⟨eq,h⟩:=translatedValue e img bnd slot hr ok sm
    refine ⟨{t with output:=t.output++[(embed e).eval t.mem]},.write h,⟨img.input,?_,img.baseReg,img.bankReg,img.reg,img.heap⟩,by simp⟩
    simp [img.output,eq]
  | seq left right il ir=>
    obtain ⟨sl,sr⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨v,left,ctx,fr⟩:=il sl t img
    obtain ⟨z,right,post,fs⟩:=ir sr v ctx
    exact ⟨z,.seq left right,post,fun i hi=>(fs i hi).trans (fr i hi)⟩
  | yes safe test next ih=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨a,sa⟩:=translatedValue _ img bnd slot hr ok.1.1.1 safe.1
    obtain ⟨b,sb⟩:=translatedValue _ img bnd slot hr ok.1.1.2 safe.2
    obtain ⟨z,path,post,fr⟩:=ih ok.1.2 t img
    exact ⟨z,.yes ⟨sa,sb⟩ (a ▸ b ▸ test) path,post,fr⟩
  | no safe test next ih=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨a,sa⟩:=translatedValue _ img bnd slot hr ok.1.1.1 safe.1
    obtain ⟨b,sb⟩:=translatedValue _ img bnd slot hr ok.1.1.2 safe.2
    obtain ⟨z,path,post,fr⟩:=ih ok.2 t img
    exact ⟨z,.no ⟨sa,sb⟩ (a ▸ b ▸ test) path,post,fr⟩
  | stop safe test=>
    simp only [permits,Bool.and_eq_true] at ok
    obtain ⟨a,sa⟩:=translatedValue _ img bnd slot hr ok.1.1 safe.1
    obtain ⟨b,sb⟩:=translatedValue _ img bnd slot hr ok.1.2 safe.2
    exact ⟨t,.stop ⟨sa,sb⟩ (a ▸ b ▸ test),img,by simp⟩
  | more safe test body rest ib ir=>
    have parts:=ok
    simp only [permits,Bool.and_eq_true] at parts
    obtain ⟨a,sa⟩:=translatedValue _ img bnd slot hr parts.1.1 safe.1
    obtain ⟨b,sb⟩:=translatedValue _ img bnd slot hr parts.1.2 safe.2
    obtain ⟨v,head,ctx,fr⟩:=ib parts.2 t img
    obtain ⟨z,tail,post,fs⟩:=ir ok v ctx
    exact ⟨z,.more ⟨sa,sb⟩ (a ▸ b ▸ test) head tail,post,fun i hi=>(fs i hi).trans (fr i hi)⟩

theorem solution (cmd:Cmd) (base bank σ w pc n:ℕ) (s u t:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (permit:permits cmd=true) (room:(embedCmd cmd).room)
    (baseFit:base<cap σ) (bankFit:bank<cap σ)
    (wide:(8*((embedCmd cmd).degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (trace:BEval (cap σ) cmd s n u) (img:Image base bank s t)
    (entry:st.pc=pc) (code:At P pc ((embedCmd cmd).emit.code pc)) (start:Matches t (view st)) :
    ∃ (ticks:ℕ) (v:NatState),BEval (cap σ) (embedCmd cmd) t n v ∧ Image base bank u v ∧
      (∀i,Untouched base bank i → v.mem i=t.mem i) ∧
      ticks ≤ ((embedCmd cmd).emit.size+2)*n ∧ (run P ω st ticks).pc=pc+(embedCmd cmd).emit.size ∧
      Matches v (view (run P ω st ticks)) ∧
      (∀ other,other≠bank → ∀a,(run P ω st ticks).mem (cell base other a)=st.mem (cell base other a)) ∧
      (∀j<ticks,¬IsCompleted P (run P ω st j)) ∧
      ∀j≤ticks,(run P ω st j).coinPos=st.coinPos ∧ usedCells (run P ω st j) ≤ usedCells st+j := by
  have hr:128<cap σ:=by
    unfold cap
    have le:=Nat.pow_le_pow_left (by omega : 3≤σ+3) 8
    omega
  obtain ⟨v,path,ctx,fr⟩:=embedRun baseFit bankFit hr trace permit t img
  obtain ⟨j,budget,pc',state,inside,frame⟩:=native_command_link _ room σ w wide t v n path P ω pc st entry code start
  refine ⟨j,v,path,ctx,fr,budget,pc',state,?_,fun i hi=>(inside i hi).2.2,frame⟩
  intro other ne a
  let i:=cell base other a
  have high:128 ≤ i:=cellHigh ..
  have reserve:Untouched base bank i:=by
    refine ⟨by omega,?_⟩
    intro b _ eq
    have pair : Nat.pair other a=Nat.pair bank b:=Nat.add_left_cancel eq
    exact ne (Nat.pair_eq_pair.mp pair).1
  apply BitVec.eq_of_toNat_eq
  exact (state.mem i (Or.inr high)).trans ((fr i reserve).trans (start.mem i (Or.inr high)).symm)
