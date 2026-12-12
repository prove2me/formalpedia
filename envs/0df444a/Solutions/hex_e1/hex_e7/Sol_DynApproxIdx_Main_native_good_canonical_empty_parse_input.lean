-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_empty_parse_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:24:01.661+00:00
-- url     : https://prove2.me/submissions/07c7be83-322a-4d7a-b8b3-1d22cb0eb234

import Definitions.hex_ed.hex_c8.Def_DynApproxIdx_Main_NativeGoodCanonicalEmptyParseInput
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

open DynApproxIdx.Main
open NativeGoodCanonicalEmptyParseInput NativeGoodCanonicalPreparedEmptyContextInput
open NativeGoodCanonicalPreparedPatchInput NativeGoodCanonicalEditStartPrepared
open NativeParseLevelsNoLetter NativeParseLevels NativeMeasuredSplice
open NativeNumericFormation
open DirectoryParseRepair MeasuredSpliceCompanion NativeLetterIngress NativePatchRelay
open NativeEditFringes DualPatchFringes
open FixedScaleController (PassRow rowAddress)
open OrderedNameTable SignatureArena PreparedParseContexts RangeTree.RAM

theorem solution : NativeGoodCanonicalEmptyParseInput.Spec := by
  intro ops ts L parseNames e i bo bn u d L' window
  intro arenas D H top U rows xs dones decs names image hH hx
  dsimp only
  intro before after hbefore hafter ctl hfit hiFit haFit bandO bandN oldAway newAway disjoint
  let a := arenaAt ops arenas 0
  let row := rows 0
  let done := doneAt ops dones 0
  have hl : 0 < H := hH
  rcases image.1.1.levels 0 hl with
    ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩
  have layout : NativeGoodCanonicalPreparedEmptyContextInput.Layout (ops 0) a D 0 H top U
      row none done (decs 0) (names 0) i bo bn before after
      (spelling L') (fun _ => false) d := {
    control := ctl
    arena := enough
    ordinal := hl
    directory := image.1.1.directory
    sourceFloor := image.1.1.sourceFloor
    sourceCapacity := cap
    heapLimit := lim
    height := height
    plane := plane
    levelFit := hfit
    oldFit := hiFit
    newFit := haFit
    extent := extent
    planeGap := gap
    upperBits := upper
    bottomBits := bottom
    dictionary := by simpa [a, row, done, hx] using dictionary
    tree := by simpa [a, row, done, hx] using tree
    ready := by simpa [a, row, done, hx] using ready
    measured := by simpa [a, row, done, hx] using measured
    faithful := by simpa [a, row, done, hx] using faithful
    oldWindow := bandO
    newWindow := bandN
    oldBeyond := oldAway
    newBeyond := newAway
    disjoint := disjoint
  }
  exact native_good_canonical_prepared_empty_context_input ops ts L parseNames e i bo bn u d L'
    window (ops 0) a D 0 H top U row none done (decs 0) (names 0) before after
    rfl hbefore hafter layout
