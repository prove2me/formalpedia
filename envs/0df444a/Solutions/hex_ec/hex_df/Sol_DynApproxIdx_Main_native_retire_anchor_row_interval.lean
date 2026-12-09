-- Prove2me | solution 1 for DynApproxIdx.Main.native_retire_anchor_row_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:33:03.561534+00:00
-- url     : https://prove2.me/submissions/2bd35e35-1bfb-447e-bdbf-e053d656ebd8

import Definitions.hex_47.hex_bd.Def_DynApproxIdx_Main_AnchorRowRetirement
import Theorems.hex_87.hex_f4.Thm_DynApproxIdx_Main_RangeTree_RAM_erase_bounded_trace
import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
import Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
import Theorems.hex_2a.hex_7c.Thm_DynApproxIdx_Main_native_register_rectangle_witness
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open DynApproxIdx.Main.AnchorRowRetirement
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

private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
private theorem addrHi (f l b j:ℕ):128 ≤ addr f l b j:=by unfold addr;omega
private theorem extract {base bank:ℕ} {t:NatState} (b:t.mem 59=base) (k:t.mem 58=bank) :
    Image base bank (localState base bank t) t:=by
  refine ⟨rfl,rfl,b,k,?_,?_⟩
  · intro j h;simp [localState,show j<128 by omega]
  · intro a ha;simp [localState,Nat.not_lt_of_ge ha]
private theorem liftLayout {base bank:ℕ} {s t:NatState} {pts:Points} {S:Set ℕ}
    (img:Image base bank s t) (rep:Layout s.mem pts S):Layout (localState base bank t).mem pts S:=by
  have field (f l b i:ℕ):(localState base bank t).mem (addr f l b i)=s.mem (addr f l b i):=by
    simp [localState,Nat.not_lt_of_ge (addrHi f l b i),img.heap _ (addrHi ..)]
  have four:(localState base bank t).mem 4=s.mem 4:=img.reg 4 (by decide)
  simpa only [Layout,field,four] using rep
private noncomputable instance decRoom (c:Cmd):Decidable c.room:=by
  induction c <;>simp only [Cmd.room] <;>infer_instance
private theorem splitInput {R n r x:ℕ} (body:Cmd) (s t:NatState) (reg:s.mem r=x)
    (path:BEval R (.seq (.read r) body) (transcripts s [x] []) n t):
    ∃m,1+m=n ∧ BEval R body (transcripts s [] []) m t:=by
  cases path with
  | seq first rest=>
    cases first with
    | read eq bd=>
      change [_]=_::_ at eq
      obtain ⟨rfl,rfl⟩:=List.cons.inj eq
      refine ⟨_,rfl,?_⟩
      simpa [transcripts,NatState.put,←reg] using rest
theorem sameStreams {c:Cmd} {R n:ℕ} {s t:NatState} (steps:BEval R c s n t) (clean:silent c=true)
    (xs ys:List ℕ):BEval R c (transcripts s xs ys) n (transcripts t xs ys) := by
  induction steps with
  | skip=>exact .skip _
  | set ok=>exact .set ok
  | store a b e=>exact .store a b e
  | read =>contradiction
  | write =>contradiction
  | seq a b ia ib=>exact .seq (ia (Bool.and_eq_true_iff.mp clean).1) (ib (Bool.and_eq_true_iff.mp clean).2)
  | yes ok test next ih=>exact .yes ok test (ih (Bool.and_eq_true_iff.mp clean).1)
  | no ok test next ih=>exact .no ok test (ih (Bool.and_eq_true_iff.mp clean).2)
  | stop ok test=>exact .stop ok test
  | more ok test body tail ib it=>exact .more ok test (ib clean) (it clean)
private theorem regReady {base bank:ℕ} {s:NatState} {pts:Points} {S:Set ℕ} (rep:AnchorPlaneOperations.Ready base bank s pts S)
    (r x:ℕ) (lo:4<r) (low:r<64):AnchorPlaneOperations.Ready base bank (s.put r x) pts S:=by
  have above (a:ℕ) (big:128 ≤ a):(s.put r x).mem a=s.mem a:=by simp [NatState.put,Function.update_of_ne (by omega : a≠r)]
  have field (f l b i:ℕ):(localState base bank (s.put r x)).mem (addr f l b i)=(localState base bank s).mem (addr f l b i):=by
    simp [localState,Nat.not_lt_of_ge (addrHi ..),above _ (high ..)]
  have four:(localState base bank (s.put r x)).mem 4=(localState base bank s).mem 4:=by simp [localState,NatState.put,Function.update_of_ne (by omega : 4≠r)]
  exact ⟨by simpa only [Layout,field,four] using rep.1,fun i hi=>(above _ (high ..)).trans (rep.2 i hi)⟩
private theorem blocked (base bank r:ℕ) (lo:58 ≤ r) (hi:r<128):Untouched base bank r:=
  ⟨lo,fun a _=>by have:=high base bank a;omega⟩
private theorem other (b bank other j:ℕ) (ne:other≠bank):Untouched b bank (cell b other j):=by
  refine ⟨by have:=high b other j;omega,?_⟩
  intro a _ eq
  have pair:Nat.pair other j=Nat.pair bank a:=Nat.add_left_cancel eq
  exact ne (Nat.pair_eq_pair.mp pair).1
private structure Regs (b k r e:ℕ) (s:NatState): Prop where
  rb:s.mem 59=b
  rk:s.mem 58=k
  cur:s.mem 60=r
  bound:s.mem 61=e
private theorem loopRun {D:ℕ} (spec:∀ (pts:Points) (active:Set ℕ) (i σ:ℕ) (s:NatState),
    active ⊆ {j | j<pts.length} → i∈active → BoundedWords (pointWords pts) σ → BoundedWords (RROp.del i).words σ →
    s.input=[i] → Layout s.mem pts active → ∃n t,BEval (cap σ) eraseCmd s n t ∧ n ≤ D*(H pts.length)^2 ∧
    t.input=[] ∧ Layout t.mem pts ((RROp.del i).apply active))
    (pts:Points) (base bank σ:ℕ) (hw:BoundedWords (pointWords pts) σ) (bb:base<cap σ) (bk:bank<cap σ)
    (large:128<cap σ ∧ σ+1<cap σ) (len r:ℕ) (S:Set ℕ) (s:NatState)
    (regs:Regs base bank r (r+len) s) (rep:AnchorPlaneOperations.Ready base bank s pts S)
    (sub:S ⊆ {i | i<pts.length}) (edge:r+len ≤ pts.length) (alive:Set.Ico r (r+len) ⊆ S):
    ∃n t,BEval (cap σ) retire s n t ∧ n ≤ 1+len*(3+D*(H pts.length)^2) ∧
      AnchorPlaneOperations.Ready base bank t pts (S \ Set.Ico r (r+len)) ∧ Regs base bank (r+len) (r+len) t ∧
      t.input=s.input ∧ t.output=s.output ∧ ∀j,Untouched base bank j → j≠60 → t.mem j=s.mem j:=by
  induction len generalizing r S s with
  | zero=>
    have h:=hw pts.length (by simp [pointWords])
    have cur:s.mem 60=r:=regs.cur
    have e:s.mem 61=r:=by simpa using regs.bound
    have ok:(reg 60).small (cap σ) s.mem ∧ (reg 61).small (cap σ) s.mem:=⟨⟨Or.inl (by decide),cur ▸ (by omega)⟩,Or.inl (by decide),e ▸ (by omega)⟩
    exact ⟨1,s,.stop ok (by change s.mem 61 ≤ s.mem 60;omega),by simp,by simpa using rep,by simpa using regs,rfl,rfl,by simp⟩
  | succ len ih=>
    have size:=hw pts.length (by simp [pointWords])
    have ir:r<pts.length:=by omega
    let a:=s.put 50 r
    have keepA (j:ℕ) (ne:j≠50):a.mem j=s.mem j:=by simp [a,NatState.put,Function.update_of_ne ne]
    have live:r∈S:=alive ⟨le_rfl,by omega⟩
    have del:BoundedWords (RROp.del r).words σ:=by intro x h;simp [RROp.words] at h;rcases h with rfl|rfl <;>omega
    have begin_:BEval (cap σ) (.set 50 (reg 60)) s 1 a:=by
      change BEval _ _ _ _ (s.put 50 r);rw [←regs.cur];exact .set ⟨Or.inl (by decide),regs.cur ▸ (by omega)⟩
    have ra:=regReady rep 50 r (by decide) (by decide)
    let src:=localState base bank a
    let tmp:=transcripts src [r] []
    obtain ⟨m,u,path,time,_,layout⟩:=spec pts S r σ tmp sub live hw del rfl ra.1
    have index:src.mem 50=r:=by simp [src,localState,a,NatState.put]
    obtain ⟨k,eq,rest⟩:=splitInput eraseBody src u index path
    let virt:=transcripts u s.input s.output
    have gate:BEval (cap σ) eraseBody src k virt:=sameStreams rest (by decide) s.input s.output
    obtain ⟨v,erased,img,bystander⟩:=embedRun bb bk large.1 gate (by decide) a (extract ((keepA 59 (by decide)).trans regs.rb) ((keepA 58 (by decide)).trans regs.rk))
    let t:=v.put 60 (r+1)
    have keepV (j:ℕ) (h:Untouched base bank j):v.mem j=s.mem j:=(bystander j h).trans (keepA j (by have:=h.1;omega))
    have fin:AnchorPlaneOperations.Ready base bank v pts (S \ {r}):=⟨liftLayout img layout,fun i hi=>(keepV _ (other _ _ (bank+1) _ (by omega))).trans (rep.2 i hi)⟩
    have vc:v.mem 60=r:=(keepV 60 (blocked _ _ _ (by decide) (by decide))).trans regs.cur
    have inc:BEval (cap σ) (incr 60) v 1 t:=by
      change BEval _ (.set 60 (reg 60+1)) _ _ (v.put 60 (r+1));rw [←vc]
      exact .set ⟨⟨Or.inl (by decide),vc ▸ (by omega)⟩,by change 1<cap σ;omega⟩
    have keepT (j:ℕ) (h:Untouched base bank j) (ne:j≠60):t.mem j=s.mem j:=by simpa [t,NatState.put,Function.update_of_ne ne] using keepV j h
    have env:Regs base bank (r+1) ((r+1)+len) t:=⟨(keepT 59 (blocked _ _ _ (by decide) (by decide)) (by decide)).trans regs.rb,
      (keepT 58 (blocked _ _ _ (by decide) (by decide)) (by decide)).trans regs.rk,by simp [t,NatState.put],
      by rw [keepT 61 (blocked _ _ _ (by decide) (by decide)) (by decide),regs.bound];omega⟩
    have more:Set.Ico (r+1) (r+1+len) ⊆ S \ {r}:=by
      intro i h;obtain ⟨lo,hi⟩:=h;exact ⟨alive ⟨by omega,by omega⟩,by simp;omega⟩
    obtain ⟨n,z,tailRun,cost,post,last,inp,out,frame⟩:=ih (r+1) _ t env (regReady fin 60 _ (by decide) (by decide))
      (fun _ h=>sub h.1) (by omega) more
    have stop:(r+1)+len=r+(len+1):=by omega
    rw [stop] at post last
    have eqSet:(S \ {r}) \ Set.Ico (r+1) (r+(len+1))=S \ Set.Ico r (r+(len+1)):=by
      ext i
      by_cases h:i∈S <;>simp [h,Set.mem_Ico]<;>omega
    have safe:(reg 60).small (cap σ) s.mem ∧ (reg 61).small (cap σ) s.mem:=⟨⟨Or.inl (by decide),regs.cur ▸ (by omega)⟩,Or.inl (by decide),regs.bound ▸ (by omega)⟩
    have bodyRun:BEval (cap σ) AnchorRowRetirement.body s (1+(k+(1+0))) t:=.seq begin_ (.seq erased (.seq inc (.skip _)))
    refine ⟨_,z,.more safe (by change s.mem 60<s.mem 61;rw [regs.cur,regs.bound];omega) bodyRun tailRun,?_,eqSet ▸ post,last,
      inp.trans img.input,out.trans img.output,fun j h ne=>(frame j h ne).trans (keepT j h ne)⟩
    simp only [Nat.succ_mul];omega
theorem solution :
    ∃D:ℕ,∀ (pts:Points) (active:Set ℕ) (r len base bank σ:ℕ) (s:NatState),
      AnchorPlaneOperations.Ready base bank s pts active → BoundedWords (pointWords pts) σ →
      base<cap σ → bank<cap σ → s.mem 59=base → s.mem 58=bank → s.mem 60=r → s.mem 61=r+len →
      active ⊆ {i | i<pts.length} → r+len ≤ pts.length → Set.Ico r (r+len) ⊆ active →
      ∃ (n:ℕ) (v:NatState),BEval (cap σ) AnchorRowRetirement.retire s n v ∧ n ≤ 1+len*(3+D*(H pts.length)^2) ∧
        AnchorPlaneOperations.Ready base bank v pts (active \ Set.Ico r (r+len)) ∧ v.mem 60=r+len ∧ v.mem 61=r+len ∧
        v.mem 59=base ∧ v.mem 58=bank ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀j,Untouched base bank j → j≠60 → v.mem j=s.mem j) ∧
        ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
          (8*(AnchorRowRetirement.retire.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorRowRetirement.retire.emit.code pc) →
          Matches s (view st) → ∃ j,j ≤ (AnchorRowRetirement.retire.emit.size+2)*n ∧ (run P ω st j).pc=pc+AnchorRowRetirement.retire.emit.size ∧
            Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
            ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  obtain ⟨D,spec⟩:=erase_bounded_trace
  refine ⟨D,?_⟩
  intro pts active r len base bank σ s ready hw bb bk rb rk rc re sub edge alive
  have large:128<cap σ ∧ σ+1<cap σ:=by
    unfold cap
    have low:=Nat.pow_le_pow_left (by omega : 3 ≤ σ+3) 8
    have hi:=Nat.pow_le_pow_right (by omega : 0<σ+3) (by decide : 1 ≤ 8)
    simp only [pow_one] at hi;omega
  obtain ⟨n,v,steps,cost,post,regs,inp,out,frame⟩:=loopRun spec pts base bank σ hw bb bk large len r active s ⟨rb,rk,rc,re⟩ ready sub edge alive
  refine ⟨n,v,steps,cost,post,regs.cur,regs.bound,regs.rb,regs.rk,inp,out,frame,?_⟩
  intro w pc st P ω wide entry code start
  obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ (by decide : AnchorRowRetirement.retire.room) σ w wide s v _ steps P ω pc st entry code start
  exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
