-- Prove2me | solution 1 for DynApproxIdx.Main.native_resume_sampled_fringe_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T04:31:19.57355+00:00
-- url     : https://prove2.me/submissions/4e943a8a-aab2-4454-99a6-526c32aab80e

import Definitions.hex_3c.hex_71.Def_DynApproxIdx_Main_NativeSampledArmFrame
import Theorems.hex_66.hex_5a.Thm_DynApproxIdx_Main_native_compress_with_preserved_query_journal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericBatch NativeNumericFormation NumericParsePass
open NativeSampledFringeArm
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem prepLength (pc : ℕ) :
    pc+(NativePrepareSerializedSidePlan.code pc).length=NativePrepareSerializedSidePlan.endAt pc := by
  let a:=NativePartitionArmArguments.program.emit.size
  let b:=NativeSideRequestInput.program.emit.size
  let c:=NativePreparePartitionPlane.cursors.emit.size
  let d:=TemporarySideJournal.route.emit.size
  let e:=NativeMaterializedQuerySide.save.emit.size
  let f:=NativeReadSideBatch.advance.emit.size
  rw [NativePrepareSerializedSidePlan.code,List.length_append,blen,NativePreparePartitionPlane.code,List.length_append,blen,List.length_append,blen,
    NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,NativeMaterializedQuerySide.code,List.length_append,blen,
    TemporarySideJournal.lookupCode,List.length_append,blen]
  change pc+(a+(b+(c+(4+(d+12+e)+f+1))))=pc+a+b+c+4+d+12+e+f+1
  omega

private theorem quiet {i : ℕ} (ge:128 ≤ i) : i∉NativeExecuteJournaledArm.touched := by
  unfold NativeExecuteJournaledArm.touched NativeSubstringArmExecution.changed NativeSubstringCompression.used
  unfold NativeInternedParsePass.registers
  open NativeInternedParsePass NativeNumericBatch NativeOrderedLookup SignatureArena in
    simp [loaderPairs,fillRegs,internRegs,spliceRegisters,splitRegisters,joinWorkRegs]
    omega

open NativeWeightedRunFormation

open NativeWeightedRunFormation
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)


theorem solution : NativeSampledFringeArm.FrameSpec := by
  intro σ w N base top pc n a p perm temp log P ω c
  dsimp only
  intro wide lay space baseTop logCap here point live initial fit cursor journal persistent transient di doo
  let u:=run P ω c n
  let finish:=NativeExecuteJournaledArm.program a.job.mode
  have fit2:=fit
  obtain ⟨_,_,_,_,_,positive,_,_,tl,hl,_,_,_,_,heap,space2,_⟩:=fit2
  obtain ⟨k,words,z,L,kt,wt,tr,out,at60,zi,zo,frame⟩:=
    native_compress_with_preserved_query_journal.1 (cap σ) (top+log.length) a (TemporarySideJournal.observe u) fit cursor logCap
  have suffix := rightAt (A:=NativePrepareSerializedSidePlan.code pc) (B:=finish.emit.code (NativePrepareSerializedSidePlan.endAt pc)) here
  rw [prepLength] at suffix
  obtain ⟨m,mt,finalPC,link,inside,peak⟩:=
    native_command_link finish (native_compress_with_preserved_query_journal.2 a.job.mode) σ w wide (TemporarySideJournal.observe u) z k tr P ω
      (NativePrepareSerializedSidePlan.endAt pc) u point suffix ⟨fun _ _=>rfl,rfl,rfl⟩
  have count:=rowCount a.job (fun p h=>(positive p h).1)
  have size := out.2.2.2.2.2.2.2.2.2.1
  change z.mem 61+6*a.job.rows.length=a.job.last at size
  have dstBound : a.job.plan.dst ≤ z.mem 61 := by omega
  let d:=run P ω u m
  have full (i : ℕ) (large:128 ≤ i) (h1:i < a.job.top ∨ a.job.top+words ≤ i)
      (h2:i < a.job.plan.dst ∨ a.job.last ≤ i) (h3:i < a.header+3 ∨ a.header+11 ≤ i) :
      d.mem i=u.mem i :=
    BitVec.eq_of_toNat_eq ((link.mem i (.inr large)).trans
      (frame i (quiet large) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have keep (i : ℕ) (large:p.persistentSide ≤ i) : d.mem i=u.mem i := by
    have low : 128 ≤ i := by have :=lay.floor;omega
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr low)).trans
      (frame i (quiet low) (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)))
  have carry (x y : ℕ) (hx:p.persistentSide ≤ x) (hy:p.persistentSide ≤ y) (known : Cache)
      (h:cached u.mem x y N known) : cached d.mem x y N known := by
    intro i hi
    exact copyCell _ (keep _ (by omega)) (keep _ (by omega)) (h i hi)
  have old := lay
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=old
  have rlog : logAt top log (TemporarySideJournal.observe d).mem := by
    intro i hi;exact (congrArg BitVec.toNat (keep _ (by omega))).trans (journal i hi)
  have together : run P ω c (n+m)=d := splitTime P ω c n m
  refine ⟨n+m,words,L,z,?_,wt,?_⟩
  · exact Nat.add_le_add_left (mt.trans (Nat.mul_le_mul_left (finish.emit.size+2) kt)) n
  rw [together]
  refine ⟨finalPC,link,out,(peak m le_rfl).1,carry _ _ le_rfl (by omega) _ persistent,carry _ _ (by omega) (by omega) _ transient,
    (link.mem 60 (.inl (by decide))).trans at60,rlog,link.input.trans (zi.trans di),link.output.trans (zo.trans doo),full,?_,?_,?_,?_⟩
  · have eq := frame 23 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
    exact BitVec.eq_of_toNat_eq ((link.mem 23 (.inl (by decide))).trans eq)
  · have eq := frame 63 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
    exact BitVec.eq_of_toNat_eq ((link.mem 63 (.inl (by decide))).trans eq)
  · intro j hj
    by_cases small : j<n
    · exact live _ small
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact (inside _ (by omega)).2.2
  · intro j hj
    by_cases small : j≤n
    · have enn : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n≤n+m by omega)
      exact (initial _ small).trans (add_le_add (add_le_add le_rfl enn) le_rfl)
    have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    have hn : (↑(j-n):ℕ∞) ≤ ↑m := by exact_mod_cast (show j-n ≤ m by omega)
    calc
      _ ≤ usedCells u+↑(j-n) := (peak _ (by omega)).2
      _ ≤ usedCells c+↑n+↑(7*a.job.n)+↑m := add_le_add (initial n le_rfl) hn
      _ = _ := by push_cast;abel
