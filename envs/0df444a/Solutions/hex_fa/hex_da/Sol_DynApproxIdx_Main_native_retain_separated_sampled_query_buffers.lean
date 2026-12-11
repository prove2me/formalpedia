-- Prove2me | solution 1 for DynApproxIdx.Main.native_retain_separated_sampled_query_buffers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:12:35.578578+00:00
-- url     : https://prove2.me/submissions/05d34adc-4db7-41b7-84bd-5894b088fbae

import Definitions.hex_dc.hex_8c.Def_DynApproxIdx_Main_NativeRetainSeparatedQueryLayer
import Theorems.hex_33.hex_aa.Thm_DynApproxIdx_Main_native_interned_parse_pass
import Theorems.hex_4e.hex_bb.Thm_DynApproxIdx_Main_native_run_query_side_packets
import Theorems.hex_06.hex_69.Thm_DynApproxIdx_Main_native_construct_measured_sampled_layer
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeSampledWholeLayer
open DynApproxIdx.Main.NativeNumericFormation (items)
open DynApproxIdx.Main.NativeReplacementTree (namedRows bitPlane)
open DynApproxIdx.Main.NativeInternedParsePass (After)
open DynApproxIdx.Main.NumericParsePass (pack)
open DynApproxIdx.Main.OrderedNameTable (Table)
open DynApproxIdx.Main.NativeLazyParseSide (Cache cached cell word)
open DynApproxIdx.Main.NativeAllQuerySides (visit)
open DynApproxIdx.Main.TemporarySideJournal (observe logAt)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem sideLength (pc : ℕ) : pc+(NativeReadSideBatch.code pc).length=NativeReadSideBatch.endAt pc := by
  rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
    NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
  change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
  unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
  omega
private theorem packetLength (pc : ℕ) : pc+(NativeRunQuerySidePackets.code pc).length=NativeRunQuerySidePackets.endAt pc := by
  unfold NativeRunQuerySidePackets.code NativeRunQuerySidePackets.endAt NativeRunQuerySidePackets.restoreAt
    NativePermanentSidePackets.code NativePermanentSidePackets.endAt
  simp only [List.length_append,blen]
  have h:=sideLength (NativePermanentSidePackets.scanAt (NativeRunQuerySidePackets.sampleAt pc))
  unfold NativePermanentSidePackets.scanAt NativeRunQuerySidePackets.sampleAt at h ⊢
  omega
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem registerIds (t : Table) (rs : List NumericParsePass.Item) :
    (namedRows t rs).map Prod.snd=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;> simpa [cell,side,flag] using h

private theorem namedLen (w : ℕ → ℕ) (t : Table) (rs : List NumericParsePass.Item) :
    (NativeNumericBatch.named w t rs).length=6*rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>
    simp only [NativeNumericBatch.named,List.length_append,ih,List.length_cons]
    cases x with
    | keep i => simp [NativeNumericBatch.filled,NativeNumericFormation.descriptor];omega
    | make key => cases key <;> simp [NativeNumericBatch.filled,NativeNumericFormation.descriptor] <;> omega
theorem solution : NativeRetainSeparatedQueryLayer.Spec := by
  intro σ w top src last frame N base cursor work journal mode next a width side L ss S xs t old p perm temp c ready retained P η pc entry installed rs trace side' tree
  unfold NativeSampledWholeLayer.code at installed
  rw [List.append_assoc] at installed
  have atPass:=leftAt installed
  have later:=afterAt installed
  rw [blen] at later
  change At P (sampleAt mode pc) _ at later
  have atSample:=leftAt later
  have atTree:=afterAt later
  rw [packetLength] at atTree
  obtain ⟨model,spelled,widths⟩:=ready.names
  obtain ⟨t₁,used,L',ticks,usedMax,pc₁,first,more,model',spell',len',spans',io₁,out₁,heap₁,early₁,peak₁⟩:=
    native_interned_parse_pass.2 σ w a.B top src last width side mode xs t L ss S P η pc c ready.widths.1
      entry atPass ready.before model spelled widths ready.partition
  let u:=run P η c t₁
  have formed := first
  obtain ⟨uTop,uEnd,descriptor,dict,stored⟩:=formed
  have qAt : (u.mem 61).toNat=last-6*rs.length := by
    change (u.mem 61).toNat+6*rs.length=last at descriptor
    omega
  have newTop : top+used ≤ last := by
    obtain ⟨_,_,_,_,_,_,_,_,h,s,_,_,_,_,_,_,_,_,_⟩:=ready.before
    omega
  have initialCoins : u.coinPos=c.coinPos := (peak₁ t₁ le_rfl).1
  obtain ⟨t₂,t₂Bound,pc₂,coins₂,frame₂,perm₂,temp₂,bits₂,ptr₂,log₂,saved₂,io₂,out₂,heap₂,early₂,peak₂⟩:=
    native_run_query_side_packets σ w frame N base (u.mem 61).toNat cursor work journal (sampleAt mode pc)
      (pack t rs).1 p perm temp P η u (ready.prepare u used first heap₁) pc₁ atSample
  let v:=run P η u t₂
  rw [initialCoins] at coins₂ temp₂ bits₂ ptr₂ log₂ heap₂
  have logFacts:=native_compose_query_side_visits w p perm temp η c.coinPos (pack t rs).1
  have logSize : trace.log.length ≤ 2*(pack t rs).1.length := logFacts.2.2.2.1
  have hip (j : ℕ) (s : j∈trace.log) :
      ∃ i < N,j=p.querySide+i ∨ j=p.queryFlag+i := by
    obtain ⟨i,member,eq⟩:=logFacts.2.2.2.2 _ s
    exact ⟨i,ready.idRange _ member,eq⟩
  have untouched (j : ℕ) (lo : 128 ≤ j) (cc : j<cursor ∨ cursor+3*(pack t rs).1.length ≤ j)
      (workApart : ∀i∈(pack t rs).1,j≠work+i) (jj : j<journal ∨ journal+2*(pack t rs).1.length ≤ j)
      (ss : j < p.querySide ∨ p.querySide+N ≤ j) (ff : j < p.queryFlag ∨ p.queryFlag+N ≤ j)
      (frameApart : j<frame+6 ∨ frame+10 ≤ j) (different : j≠frame+16) : v.mem j=u.mem j := by
    refine heap₂ j lo cc workApart ?_ ?_ frameApart different
    · change j<journal ∨ journal+trace.log.length ≤ j
      omega
    · intro bad
      obtain ⟨i,near,side⟩:=hip j bad
      rcases side with rfl|rfl <;> omega
  have bits : bitPlane work side' (observe v).mem (namedRows t rs) := by
    intro r hr
    have idMember : r.2∈(pack t rs).1 := registerIds t rs ▸ List.mem_map_of_mem hr
    obtain ⟨b,choice,wordAt⟩:=bits₂ _ idMember
    have selection : side' r.2=b := by change selected perm trace r.2=b;unfold selected;rw [choice];rfl
    change (v.mem (work+r.2)).toNat=(if side' r.2 then 1 else 0)
    rw [selection,wordAt]
    cases b
    · simp [word]
    · have h : 1 < 2^w := Nat.one_lt_pow (Nat.ne_of_gt ready.word) (by decide)
      simp [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  have buildInput:=ready.construct u v used side' first frame₂ saved₂ bits untouched
  obtain ⟨t₃,nodes,done,t₃Bound,spaceBound,oldSubset,pc₃,measured,frame₃,dict₃,heap₃,io₃,out₃,early₃,peak₃⟩:=
    native_construct_measured_sampled_layer σ w (top+used) (u.mem 61).toNat last frame work next a width side'
      (namedRows t rs) (pack t rs).2 old v buildInput ready.widths.2 P η (treeAt mode pc) pc₂ atTree
  let d:=run P η v t₃
  have endRun : run P η c (t₁+(t₂+t₃))=d := by unfold d v u;rw [consecutive,consecutive]
  obtain ⟨⟨lp,lf,lq,lqf,lj⟩,hp,hf,hq,hqf,hj,np,nf,nq,nqf,nj⟩:=ready.retained
  have keepPlane (b : ℕ) (lo : 128 ≤ b) (segment : b+N ≤ top ∨ a.jobs+a.limit ≤ b)
      (corner : frame+4 < b ∨ b+N ≤ frame+4) (i : ℕ) (hi : i<N) : d.mem (b+i)=v.mem (b+i) :=
    heap₃ _ (by omega) (by omega) (by omega)
  have keepLog (i : ℕ) (hi : i<trace.log.length) : d.mem (journal+i)=v.mem (journal+i) := by
    have extent : i < 2*(pack t (items mode side xs)).1.length := hi.trans_le logSize
    exact heap₃ _ (by omega) (by omega) (by omega)
  have fTop : a.jobs+a.limit ≤ frame := buildInput.arena.2.2.1
  have fLo : 128 ≤ frame := buildInput.arena.2.2.2.1
  obtain ⟨qLow,qJobs,qFrame,_⟩:=retained.placed
  change 128 ≤ last-6*rs.length at qLow
  change a.jobs+a.limit ≤ last-6*rs.length at qJobs
  change last ≤ frame at qFrame
  obtain ⟨qCursor,qWork,qJournal,qSide,qFlag⟩:=retained.isolated
  have outsideBand (j a₀ a₁ : ℕ) (within : last-6*rs.length ≤ j ∧ j<last)
      (apart : NativeRetainSeparatedQueryLayer.BandApart (last-6*rs.length) last a₀ a₁) :
      j<a₀ ∨ a₁ ≤ j := by unfold NativeRetainSeparatedQueryLayer.BandApart at apart;omega
  have storedFinal : NativeNumericFormation.wordsAt (observe d).mem (last-6*rs.length) (NativeNumericBatch.named width t rs) := by
    intro i hi
    let j:=last-6*rs.length+i
    have length := namedLen width t rs
    have enough : 6*rs.length ≤ last := by
      change (u.mem 61).toNat+6*rs.length=last at descriptor
      omega
    have region : last-6*rs.length ≤ j ∧ j<last := by unfold j;omega
    have dq : d.mem j=v.mem j := heap₃ _ (by omega) (by omega) (Or.inr (by omega))
    have uq : v.mem j=u.mem j := by
      refine untouched j (by omega) (outsideBand _ _ _ region qCursor) ?_
        (outsideBand _ _ _ region qJournal) (outsideBand _ _ _ region qSide)
        (outsideBand _ _ _ region qFlag) (.inl (by omega)) (by omega)
      intro id mem
      have off := outsideBand _ _ _ region qWork
      have idFit := ready.idRange id mem
      omega
    change (d.mem j).toNat=_
    rw [dq,uq]
    unfold j
    rw [←qAt]
    exact stored i hi
  have bitsFinal : bitPlane work side' (observe d).mem (namedRows t rs) := by
    intro r hr
    have idMember : r.2∈(pack t rs).1 := registerIds t rs ▸ List.mem_map_of_mem hr
    have idFit := ready.idRange _ idMember
    have sepWork : work+N ≤ frame := (ready.prepare u used first heap₁).separation.2.1
    have workLo : 128 ≤ work := (ready.prepare u used first heap₁).lower.2.1
    have afterJobs := retained.work
    have same := heap₃ (work+r.2) (by omega) (by omega) (by omega)
    exact (congrArg BitVec.toNat same).trans (bits _ hr)
  have callerFrame (j : ℕ) (hi : frame+17 ≤ j) : d.mem j=c.mem j := by
    obtain ⟨cursorEnd,workEnd,logEnd,pSideEnd,pFlagEnd,qSideEnd,qFlagEnd⟩:=(ready.prepare u used first heap₁).separation
    change cursor+3*(pack t rs).1.length ≤ frame at cursorEnd
    change journal+2*(pack t rs).1.length ≤ frame at logEnd
    have afterBuild := heap₃ j (by omega) (by omega) (Or.inr (by omega))
    have afterSample := untouched j (by omega) (Or.inr (by omega)) (fun id mem=>by have := ready.idRange id mem;omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
    have afterIntern := heap₁ j (.inr (by omega)) (by simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,
      SignatureArena.internRegs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs];omega)
      (Or.inr (by omega)) (Or.inr (by omega))
    exact afterBuild.trans (afterSample.trans afterIntern)
  have preserved (j : ℕ) (ok : NativeRetainSeparatedQueryLayer.Protected top used (last-6*rs.length) last frame
      N cursor work journal a p (pack t rs).1.length j) : d.mem j=c.mem j := by
    obtain ⟨floor,alo,copies,cursors,ws,logs,qs,qf,fr,building⟩:=ok
    have right := heap₃ j floor (by omega) building
    have middle := untouched j floor cursors (fun id hit=>by have := ready.idRange id hit;omega) logs qs qf
      (by omega) (by omega)
    rw [←qAt] at copies
    have left := heap₁ j (.inr floor) (by simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,
      SignatureArena.internRegs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs];omega)
      alo copies
    exact right.trans (middle.trans left)
  have localFrame (i : ℕ) (count : i < 4) : d.mem (frame+i)=c.mem (frame+i) := by
    obtain ⟨cursorEnd,workEnd,logEnd,pSideEnd,pFlagEnd,qSideEnd,qFlagEnd⟩:=(ready.prepare u used first heap₁).separation
    change cursor+3*(pack t rs).1.length ≤ frame at cursorEnd
    change journal+2*(pack t rs).1.length ≤ frame at logEnd
    apply preserved
    refine ⟨by omega,Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),
      Or.inr (by omega),Or.inr (by omega),Or.inl (by omega),Or.inr (by omega)⟩
  have total : t₁+(t₂+t₃) ≤ budget mode next a width side side' xs t := by
    unfold budget
    rw [Nat.add_assoc]
    exact Nat.add_le_add ticks (Nat.add_le_add t₂Bound t₃Bound)
  refine ⟨t₁+(t₂+t₃),used,nodes,done,L',total,usedMax,spaceBound,oldSubset,more,len',model',spell',spans',?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endRun]
    exact pc₃
  · exact endRun ▸ measured
  · exact endRun ▸ frame₃
  · exact endRun ▸ dict₃
  · rw [endRun]
    exact (peak₃ t₃ le_rfl).1.trans coins₂
  · rw [endRun]
    intro i hi
    exact copyCell (perm i) (keepPlane _ lp hp np i hi) (keepPlane _ lf hf nf i hi) (perm₂ i hi)
  · rw [endRun]
    intro i hi
    exact copyCell (trace.cache i) (keepPlane _ lq hq nq i hi) (keepPlane _ lqf hqf nqf i hi) (temp₂ i hi)
  · rw [endRun]
    exact (congrArg BitVec.toNat (heap₃ _ (by omega) (by omega) (Or.inr (by omega)))).trans ptr₂
  · rw [endRun]
    intro i hi
    exact (congrArg BitVec.toNat (keepLog i hi)).trans (log₂ i hi)
  · exact endRun ▸ storedFinal
  · exact endRun ▸ bitsFinal
  · exact endRun ▸ localFrame
  · exact endRun ▸ callerFrame
  · exact endRun ▸ preserved
  · rw [endRun]
    exact io₃.trans (io₂.trans io₁)
  · rw [endRun]
    exact out₃.trans (out₂.trans out₁)
  · intro j lt
    by_cases earlier : j<t₁
    · exact (early₁ _ earlier).2.2
    · by_cases mid : j<t₁+t₂
      · rw [show j=t₁+(j-t₁) by omega,consecutive]
        exact early₂ _ (by omega)
      · rw [show j=t₁+(t₂+(j-(t₁+t₂))) by omega,consecutive,consecutive]
        exact early₃ _ (by omega)
  · intro j le
    by_cases earlier : j ≤ t₁
    · exact (peak₁ j earlier).2.trans (add_le_add_right (ENat.natCast_le_natCast.mpr le) _)
    · by_cases mid : j ≤ t₁+t₂
      · rw [show j=t₁+(j-t₁) by omega,consecutive]
        change usedCells (run P η u (j-t₁)) ≤ usedCells c+(↑(t₁+(t₂+t₃)) : ℕ∞)
        calc
          _ ≤ usedCells u+↑t₂ := peak₂ _ (by omega)
          _ ≤ (usedCells c+↑t₁)+↑t₂ := add_le_add (peak₁ t₁ le_rfl).2 le_rfl
          _ ≤ _ := by
            simp only [Nat.cast_add,←add_assoc]
            exact le_self_add
      · rw [show j=t₁+(t₂+(j-(t₁+t₂))) by omega,consecutive,consecutive]
        change usedCells (run P η v (j-(t₁+t₂))) ≤ usedCells c+(↑(t₁+(t₂+t₃)) : ℕ∞)
        calc
          _ ≤ usedCells v+↑t₃ := (peak₃ _ (by omega)).2
          _ ≤ (usedCells u+↑t₂)+↑t₃ := add_le_add (peak₂ t₂ le_rfl) le_rfl
          _ ≤ ((usedCells c+↑t₁)+↑t₂)+↑t₃ := add_le_add (add_le_add (peak₁ t₁ le_rfl).2 le_rfl) le_rfl
          _ = _ := by simp only [Nat.cast_add,add_assoc]
