-- Prove2me | solution 1 for DynApproxIdx.Main.native_finish_edit_patch_framed
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:23:49.316354+00:00
-- url     : https://prove2.me/submissions/522cf619-cfba-408b-ade4-5b1ea0aa5a28

import Definitions.hex_ec.hex_cb.Def_DynApproxIdx_Main_NativeFinishEditPatchFramed
import Theorems.hex_25.hex_3a.Thm_DynApproxIdx_Main_native_sample_both_serialized_parent_windows
import Theorems.hex_33.hex_ab.Thm_DynApproxIdx_Main_native_relay_commit_edit_patch_framed
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeNumericFormation NativePermanentSideArguments NativeFinishEditPatch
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
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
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

private theorem sideLength (pc : ℕ) : pc+(NativeReadSideBatch.code pc).length=NativeReadSideBatch.endAt pc := by
  rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
    NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
  change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
  unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
  omega

private theorem fullLength (pc : ℕ) (x : Window) : pc+(NativePermanentPatchSides.code pc x).length=NativePermanentPatchSides.endAt pc x := by
  rw [NativePermanentPatchSides.code,NativePermanentSidePackets.code,List.length_append,List.length_append,blen,blen]
  have h:=sideLength (NativePermanentSidePackets.scanAt (NativePermanentPatchSides.scanAt pc x))
  change _=NativePermanentPatchSides.endAt pc x at h
  unfold NativePermanentSidePackets.scanAt NativePermanentPatchSides.scanAt at h ⊢
  omega

private theorem pairLength (pc : ℕ) : pc+(NativePermanentPatchSidePair.code pc).length=NativePermanentPatchSidePair.endAt pc := by
  have h:=fullLength pc .old
  have h':=fullLength (NativePermanentPatchSidePair.newAt pc) .new
  change (NativePermanentPatchSidePair.newAt pc)+_=NativePermanentPatchSidePair.endAt pc at h'
  change _=NativePermanentPatchSidePair.newAt pc at h
  rw [NativePermanentPatchSidePair.code,List.length_append]
  omega

private theorem observed {w : ℕ} (s : Config w) : Matches (TemporarySideJournal.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

theorem solution : NativeFinishEditPatchFramed.Spec := by
  intro σ w N base pc a b W cache P ω c p trace side cap start next fit safe wide begin here entry
  obtain ⟨n,nt,point,coins,updated,empty,bits,ui,uo,frame,live0,peak0⟩:=native_sample_both_serialized_parent_windows σ w N base a.U b.oldSrc b.newSrc pc b.oldIDs b.newIDs W cache P ω c
    start next fit (leftAt here) entry
  let u:=run P ω c n
  let s:=TemporarySideJournal.observe u
  obtain ⟨first,second,h0,h1,h2,ready⟩:=begin u coins updated frame
  obtain ⟨room,k,words,y,z,d,done,kt,wt,tr,output,yframe,pas,heap,dir,depth,cut,rem,array,len,controls,rows,oldBuf,newBuf,widths,di,doo,after⟩:=
    native_relay_commit_edit_patch_framed a.mode a.arena a.pass a.layers a.table a.top a.U a.source a.row a.original a.cut a.remove
      a.widths a.sides a.rows a.old b.rank b.oldRows.length b.newSrc b.newRows.length b.oldSrc b.oldDst b.newSrc b.newDst W.side b.widths side b.table
      b.oldRows b.newRows b.L b.L' b.L'' b.symbols b.more s first second h0 h1 h2 ready
  rw [cap] at tr
  have relayCode:=afterAt (A:=NativePermanentPatchSidePair.code pc) (B:=(NativeRelayCommitPatch.program a.mode).emit.code (relayAt pc)) here
  rw [pairLength] at relayCode
  obtain ⟨m,mt,finish,link,inside,peak⟩:=native_command_link _ room σ w wide s d k tr P ω (relayAt pc) u point relayCode (observed u)
  let q:=run P ω u m
  have keep (i:ℕ) (hi:Safe a b i) : q.mem i=u.mem i := by
    obtain ⟨bound,a0,a1,a2,a3,a4⟩:=hi
    exact BitVec.eq_of_toNat_eq ((link.mem i (.inr bound)).trans (after i a0 a1 a2 a3 a4))
  have retained : cached q.mem p.querySide p.queryFlag N trace.cache := by
    intro j valid
    obtain ⟨l,r⟩:=safe j valid
    exact copyCell (trace.cache j) (keep _ l) (keep _ r) (updated j valid)
  have p1 : Progress P ω c n (7*(b.oldIDs.length+b.newIDs.length)) := ⟨live0,peak0⟩
  have p2 : Progress P ω u m 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peak i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have all := join P ω c n m (7*(b.oldIDs.length+b.newIDs.length)) 0 p1 p2
  have time : n+m ≤ budget a b := by
    have h:=mt.trans (Nat.mul_le_mul_left _ kt)
    unfold budget
    omega
  refine ⟨n+m,words,d,y,z,done,time,wt,?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  exact ⟨finish,(peak m le_rfl).1.trans coins,retained,output,
    ⟨s,fun i hi pr=>congrArg BitVec.toNat (frame i hi pr),yframe⟩,link,pas,heap,dir,depth,cut,rem,array,len,controls,rows,oldBuf,newBuf,widths,
    link.input.trans (di.trans ui),link.output.trans (doo.trans uo),all.1,by simpa using all.2⟩
