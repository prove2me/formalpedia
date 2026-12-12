-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_patch_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T13:45:37.44304+00:00
-- url     : https://prove2.me/submissions/7c98c71e-7f87-472d-9292-69f441e662b7

import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput

open DynApproxIdx.Main
open NativeGoodCanonicalPreparedPatchInput NativeGoodCanonicalEditStartPrepared
open NativeGoodTextImage NativeLetterIngress NativeNumericFormation NativePatchRelay
open DualPatchFringes OrderedNameTable NativeMeasuredSplice NativeEditFringes
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution :
    NativeGoodCanonicalPreparedPatchInput.Spec := by
  intro ops ts L parseNames e i bo bn u d L' window
  rcases window with ⟨textWindows, name', preserve, canonical, hdata⟩
  rcases hdata with ⟨named, oldWords, newWords⟩
  intro op a D j H top U row x done dec name before after hbefore hafter layout
  have oldIds : List.map name' (List.replicate e.oldLength
      (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i))) =
      List.replicate e.oldLength (u.mem 56) := by
    simp [named]
  have newIds : List.map name' (List.replicate e.newLength
      (ParseSymbol.letter (NativeLetterIngress.editLetter e ts i))) =
      List.replicate e.newLength (u.mem 56) := by
    simp [named]
  have oldWords' : wordsAt d.mem bo
      (source (spelling L') (fun _ => false) before) := by
    simpa [hbefore, oldIds] using oldWords
  have newWords' : wordsAt d.mem bn
      (source (spelling L') (fun _ => false) after) := by
    simpa [hafter, newIds] using newWords
  exact {
    control := layout.control
    arena := layout.arena
    ordinal := layout.ordinal
    directory := layout.directory
    sourceFloor := layout.sourceFloor
    sourceCapacity := layout.sourceCapacity
    heapLimit := layout.heapLimit
    height := layout.height
    plane := layout.plane
    levelFit := layout.levelFit
    oldFit := layout.oldFit
    newFit := layout.newFit
    extent := layout.extent
    planeGap := layout.planeGap
    upperBits := layout.upperBits
    bottomBits := layout.bottomBits
    dictionary := layout.dictionary
    tree := layout.tree
    ready := layout.ready
    measured := layout.measured
    faithful := layout.faithful
    oldWindow := layout.oldWindow
    newWindow := layout.newWindow
    oldBeyond := layout.oldBeyond
    newBeyond := layout.newBeyond
    disjoint := layout.disjoint
    oldWords := oldWords'
    newWords := newWords'
    controls := layout.controls
  }
