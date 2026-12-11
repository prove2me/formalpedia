-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_parent_parse_patch_with_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:38:08.328485+00:00
-- url     : https://prove2.me/submissions/4dbf047c-1325-45bd-aa8d-e1d367638f0a

import Definitions.hex_44.hex_66.Def_DynApproxIdx_Main_NativeEmitParentPatchOrigin
import Theorems.hex_5e.hex_87.Thm_DynApproxIdx_Main_native_execute_patch_pair_with_origin
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_c2.hex_98.Thm_DynApproxIdx_Main_native_prepare_and_save_patch_origin
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad NativeExecutePatchPair
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass MeasuredParseEndpoints NativeEmitParentPatch
open NativePatchWindowCommit (topField rootField)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem observed {w : ℕ} (s : Config w) : Matches (FixedScaleController.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem progress {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {s : Config w} {n : ℕ}
    (o : ∀j<n,¬IsCompleted P (run P ω s j)) (b : ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑j) :
    Progress P ω s n 0 := ⟨o,fun i hi=>by simpa using (b i hi).trans (add_le_add le_rfl (by exact_mod_cast hi))⟩

private theorem joinCoin {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m : ℕ)
    (a : ∀i ≤ n,(run P ω s i).coinPos=s.coinPos)
    (b : ∀i ≤ m,(run P ω (run P ω s n) i).coinPos=(run P ω s n).coinPos) :
    ∀i ≤ n+m,(run P ω s i).coinPos=s.coinPos := by
  intro i hi
  by_cases first:i ≤ n
  · exact a i first
  rw [show i=n+(i-n) by omega,splitTime]
  exact (b _ (by omega)).trans (a n le_rfl)

private theorem targetOld (op : FragmentPass) (name : ParseSymbol→ℕ) (pre suf sb sa : Tokens) (mid last : ℕ) (ids : List ℕ) :
    (window (edges op name pre suf) mid last ids sb).target (edges op name pre suf)=(LocalParseSplice.lift op (info op pre) (info op suf) sb sa).old := by
  cases op <;> rfl
private theorem targetNew (op : FragmentPass) (name : ParseSymbol→ℕ) (pre suf sb sa : Tokens) (mid last : ℕ) (ids : List ℕ) :
    (window (edges op name pre suf) mid last ids sa).target (edges op name pre suf)=(LocalParseSplice.lift op (info op pre) (info op suf) sb sa).new := by
  cases op <;> rfl

private theorem packedLength (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>simp [pack,ih]

private theorem putNe' (s : NatState) (v i : ℕ) (h : i≠50) : (s.put 50 v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne h]
private theorem nodeBelow {B R top r : ℕ} (s : NatState) (t : Table) (h : SignatureArena.optionPlaced B R top s r t) :
    ∀ p∈SignatureProvenance.optional s r t,p+13 ≤ top := by
  cases t with
  | none => intro p hp;simp [SignatureProvenance.optional] at hp
  | some a => intro p hp;exact (native_transport_signature_reachable_records.2.1 B R top (s.mem r) s.mem _ h p hp).2

theorem solution : NativeEmitParentPatchOrigin.Spec := by
  intro σ bits pc B root op a D j H top U row x done dec name i bo bn lo ln before after sb sa w side t L P ω c pre suf e old fresh patch radix input origin wide0 wide1 begin here entry
  let s:=FixedScaleController.observe c
  obtain ⟨room,k,z,kt,tr,prep⟩:=native_prepare_and_save_patch_origin op a D j H top U row x done dec name i bo bn before after w side s input origin
  rw [radix] at tr
  obtain ⟨n,nt,npc,linked,live0,peak0⟩:=native_command_link _ room σ bits wide0 s z k tr P ω pc c entry (leftAt here) (observed c)
  let u:=run P ω c n
  have actual : NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after w side s (observe u) := by
    obtain ⟨zi,zo,rec,orig,left,right,frame⟩:=prep
    have regs (i : ℕ) (small : i<64) : (observe u).mem i=z.mem i := linked.mem i (.inl small)
    have high (i : ℕ) (lo:128 ≤ i) : (observe u).mem i=z.mem i := linked.mem i (.inr lo)
    have carry (mid field : ℕ) (xs : List ℕ) (a b : Edge) (low:131 ≤ mid) (hf:128 ≤ field) (old : span z.mem field mid w side a b xs) :
        span (observe u).mem field mid w side a b xs := by
      refine ⟨(high _ hf).trans old.1,(high _ (by omega)).trans old.2.1,?_⟩
      intro i hi
      have al : a.toList.length ≤ 1 := by cases a <;> simp
      exact (high _ (by omega)).trans (old.2.2 i hi)
    obtain ⟨a,b,c0,d,r⟩:=rec
    refine ⟨linked.input.trans zi,linked.output.trans zo,⟨(regs 48 (by decide)).trans a,(regs 49 (by decide)).trans b,(regs 62 (by decide)).trans c0,
      (regs 63 (by decide)).trans d,(regs 50 (by decide)).trans r⟩,(high _ (by decide)).trans orig,
      carry _ _ _ _ _ input.oldWindow.1 (by decide) left,carry _ _ _ _ _ input.newWindow.1 (by decide) right,?_⟩
    exact fun i h no=>(high i h.1).trans (frame i h no)
  obtain ⟨oldReady,newReady,lowU⟩:=begin u actual
  have afterAt0:=afterAt (A:=(NativePrepareEditPatchBuffers.program op).emit.code pc) (B:=NativeExecutePatchPair.code (compressAt pc op) (NativeParseInfo.kind op)) here
  rw [blen] at afterAt0
  let t':=(pack t (old.rows e side)).2
  obtain ⟨m,wo,wn,so,sn,ro,rn,L',L'',g0,g1,v,mt,mpc,oldPost,newPost,plD,orgD,nodesD,as0,ac0,rows0,di,doo,frame,live1,peak1⟩:=
    native_execute_patch_pair_with_origin σ bits B top root (compressAt pc op) e old fresh w side t L P ω u oldReady newReady lowU wide1 afterAt0 npc
  let d:=run P ω u m
  have first : old.target e=patch.old := targetOld op name pre suf sb sa bo lo before
  have second : fresh.target e=patch.new := targetNew op name pre suf sb sa bn ln after
  obtain ⟨wt0,pre0,model0,spell0,_,measure0,_,st0,_,_,_,_,_,_,_,_,_⟩:=oldPost
  obtain ⟨wt1,pre1,model1,spell1,_,measure1,_,st1,_,_,_,tp,rt,as1,ac1,rows1,_⟩:=newPost
  have hlo : 157 < top := oldReady.2.1
  have oldLo : 157 < so := by have H:=oldReady.1;omega
  have bnLo : 157 < fresh.source := by
    have no := input.newBeyond
    have Ulo : 192 ≤ U := by
      have h := input.sourceFloor
      have u := input.sourceCapacity
      have e := input.heapLimit
      have d := input.directory
      unfold DirectoryParseRepair.minSource at h
      omega
    have n : e.lower.toList.length ≤ 1 := by cases h:e.lower <;> simp
    change 157 < bn-3*e.lower.toList.length
    unfold scratch at no
    omega
  have newLo : 157 < sn := by omega
  have save : (d.mem savedOrigin).toNat=patch.start := by
    have f : d.mem savedOrigin=u.mem savedOrigin := frame _ (by decide) (.inl (by change 155<top;omega)) (.inl (by change 155<so;omega))
      (.inl (by change 155<sn;omega)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (congrArg BitVec.toNat f).trans actual.2.2.2.1
  have l0 : (old.rows e side).length=patch.old.length := (packedLength t _).symm.trans (spell0.length_eq.trans (congrArg List.length first))
  have l1 : (fresh.rows e side).length=patch.new.length := (packedLength t' _).symm.trans (spell1.length_eq.trans (congrArg List.length second))
  have q0 := progress (fun j hi=>(live0 j hi).2.2) (fun j hi=>(peak0 j hi).2)
  have q1 : Progress P ω u m 0 := ⟨live1,fun j hi=>by simpa using (peak1 j hi).2⟩
  have prog:=join P ω c n m 0 0 q0 q1
  have coins:=joinCoin P ω c n m (fun j hi=>(peak0 j hi).1) (fun j hi=>(peak1 j hi).1)
  refine ⟨n+m,wo,wn,so,sn,ro,rn,L',L'',?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  have treeU : SignatureArena.optionPlaced B (cap σ) top ((SignatureArena.observe u).put 50 root) 50 t := oldReady.2.2.1.tree
  have Ufit : top ≤ U := by have h1:=input.sourceCapacity;have h2:=input.heapLimit;omega
  have beyond : scratch U+67 ≤ bo-3 := input.oldBeyond
  have beyond' : scratch U+67 ≤ bn-3 := input.newBeyond
  have transC:=native_transport_signature_reachable_records.2.2 B (cap σ) top B top 50 50 ((SignatureArena.observe u).put 50 root)
    ((SignatureArena.observe c).put 50 root) t treeU le_rfl le_rfl (by simp [NatState.put])
    (by
      intro p hp k hk
      have l1:=lowU p hp
      have l2:=nodeBelow _ t treeU p hp
      rw [putNe' _ _ _ (by omega),putNe' _ _ _ (by omega)]
      have kp : kept U bo bn before.length after.length (p+k) := by
        unfold kept active scratch oldSpan newSpan at *;omega
      exact (actual.2.2.2.2.2.2 (p+k) kp (by change p+k≠155;omega)).symm)
  have originC : ∀ j∈SignatureProvenance.optional ((SignatureArena.observe (run P ω u m)).put 50 rn) 50 (pack t' (fresh.rows e side)).2,j<top →
      j∈SignatureProvenance.optional ((SignatureArena.observe c).put 50 root) 50 t := by
    intro p hp hlt;rw [transC.2];exact orgD p hp hlt
  refine ⟨by have nn:=nt.trans (Nat.mul_le_mul_left _ kt);omega,wt0,wt1,mpc,pre0,pre1,model0,model1,plD,nodesD,originC,save,tp,rt,as0,ac0.trans l0,as1,ac1.trans l1,
    rows0,rows1,by simpa only [first] using spell0,by simpa only [second] using spell1,by simpa only [first] using measure0,by simpa only [second] using measure1,
    ?_,di.trans actual.1,doo.trans actual.2.1,prog.1,fun i hi=>⟨coins i hi,by simpa using prog.2 i hi⟩⟩
  intro j kept saved h s0 s1 f0 f1 p0 p1 p2 p3
  have before := actual.2.2.2.2.2.2 j kept saved
  exact (frame j kept.1 h s0 s1 f0 f1 p0 p1 p2 p3).trans (BitVec.eq_of_toNat_eq before)
