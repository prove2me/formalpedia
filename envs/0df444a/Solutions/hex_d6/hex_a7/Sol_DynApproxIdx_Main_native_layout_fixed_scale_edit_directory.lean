-- Prove2me | solution 1 for DynApproxIdx.Main.native_layout_fixed_scale_edit_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:35:33.869693+00:00
-- url     : https://prove2.me/submissions/ab1b80d4-e1d5-4dd2-80e1-de1ed1739597

import Definitions.hex_9a.hex_94.Def_DynApproxIdx_Main_NativeEditDirectoryWalk
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeEditDirectoryWalk NativePatchWindowLoad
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

private theorem parentLength (pc : ℕ) (op : FragmentPass) : pc+(NativeEmitParentPatch.code pc op).length=NativeEmitParentPatch.endAt pc op := by
  have winLen (pc : ℕ) (x : Window) (mode : NativeNumericFormation.Pass) :
      pc+(NativeExecutePatchWindow.code pc x mode).length=NativeExecutePatchWindow.endAt pc x mode := by
    simp only [NativeExecutePatchWindow.code,NativeExecutePatchWindow.endAt,NativeExecutePatchWindow.commitAt,NativeExecutePatchWindow.emissionAt,List.length_append,blen]
    omega
  let p:=NativeEmitParentPatch.compressAt pc op
  let mode:=NativeParseInfo.kind op
  have h:=winLen p .old mode
  have h':=winLen (NativeExecutePatchPair.newAt p mode) .new mode
  change _=NativeExecutePatchPair.newAt p mode at h
  change _=NativeEmitParentPatch.endAt pc op at h'
  simp only [NativeEmitParentPatch.code,NativeExecutePatchPair.code,List.length_append,blen]
  change pc+((NativePrepareEditPatchBuffers.program op).emit.size+((NativeExecutePatchWindow.code p .old mode).length+
    (NativeExecutePatchWindow.code (NativeExecutePatchPair.newAt p mode) .new mode).length))=_
  change pc+(NativePrepareEditPatchBuffers.program op).emit.size+_=NativeExecutePatchPair.newAt p mode at h
  omega

private theorem finishLength (pc : ℕ) (mode : NativeNumericFormation.Pass) :
    pc+(NativeFinishEditPatch.code pc mode).length=NativeFinishEditPatch.endAt pc mode := by
  have h:=pairLength pc
  rw [NativeFinishEditPatch.code,List.length_append,blen]
  unfold NativeFinishEditPatch.endAt NativeFinishEditPatch.relayAt
  omega

private theorem layerLength (pc : ℕ) (op : FragmentPass) : pc+(NativeExecuteEditLayer.code pc op).length=NativeExecuteEditLayer.endAt pc op := by
  have a:=parentLength (NativeExecuteEditLayer.parentAt pc) op
  have b:=finishLength (NativeExecuteEditLayer.relayAt pc op) (NativeParseInfo.kind op)
  change _=NativeExecuteEditLayer.relayAt pc op at a
  change _=NativeExecuteEditLayer.endAt pc op at b
  simp only [NativeExecuteEditLayer.code,List.length_append,blen]
  unfold NativeExecuteEditLayer.parentAt at a ⊢
  omega

private theorem selectLength (pc half runs exit : ℕ) : pc+(NativeSelectEditPass.code pc half runs exit).length=NativeSelectEditPass.endAt pc := by
  simp only [NativeSelectEditPass.code,NativeSelectEditPass.endAt,NativeSelectEditPass.chooseAt,NativeSelectEditPass.modeAt,NativeSelectEditPass.guardAt,
    NativeBranchBoundedUnsigned.code,List.length_append,List.length_cons,List.length_nil,blen]
  omega

theorem solution : NativeEditDirectoryWalk.Layout := by
  intro pc P here
  have g : pc+(NativeSelectEditPass.code pc (halfAt pc) (runsAt pc) (exitAt pc)).length=runsAt pc := selectLength ..
  have afterGuard:=afterAt (A:=NativeSelectEditPass.code pc (halfAt pc) (runsAt pc) (exitAt pc)) here
  rw [g] at afterGuard
  have run := leftAt afterGuard
  have afterRun:=afterAt (A:=NativeExecuteEditLayer.code (runsAt pc) .runs) afterGuard
  rw [layerLength] at afterRun
  change At P (runsEnd pc) _ at afterRun
  have skip : P[runsEnd pc]?=some (.jmp pc) := by simpa using afterRun 0 (by simp)
  have half:=afterAt (A:=[(Instr.jmp pc)]) afterRun
  change At P (halfAt pc) _ at half
  have afterHalf:=afterAt (A:=NativeExecuteEditLayer.code (halfAt pc) (.half ∅)) half
  rw [layerLength] at afterHalf
  change At P (halfEnd pc) _ at afterHalf
  have back : P[halfEnd pc]?=some (.jmp pc) := by simpa using afterHalf 0 (by simp)
  refine ⟨leftAt here,run,skip,fun _=>leftAt half,fun _=>back,?_⟩
  have h0:=layerLength (runsAt pc) .runs
  have h1:=layerLength (halfAt pc) (.half ∅)
  have h2 : halfAt pc=runsEnd pc+1 := rfl
  have h3 : exitAt pc=halfEnd pc+1 := rfl
  change _=runsEnd pc at h0
  change _=halfEnd pc at h1
  simp only [NativeEditDirectoryWalk.code,List.length_append,List.length_cons,List.length_nil]
  omega
