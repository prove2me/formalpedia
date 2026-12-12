-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_empty_context_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:08:54.769309+00:00
-- url     : https://prove2.me/submissions/7b7847cf-8ef6-4936-afa6-0cf94f0e866d

import Definitions.hex_f4.hex_f3.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedEmptyContextInput
import Theorems.hex_8d.hex_d0.Thm_DynApproxIdx_Main_native_good_empty_context_edges
import Theorems.hex_e3.hex_70.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_input

open DynApproxIdx.Main
open NativeGoodCanonicalPreparedEmptyContextInput NativeGoodCanonicalPreparedPatchInput
open NativeGoodCanonicalEditStartPrepared NativeGoodTextImage NativeLetterIngress
open NativeNumericFormation NativePatchRelay DualPatchFringes OrderedNameTable
open NativeMeasuredSplice NativeEditFringes DirectoryParseRepair NativeRunBoundaries
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution : NativeGoodCanonicalPreparedEmptyContextInput.Spec := by
  intro ops ts L parseNames e i bo bn u d L' window
  intro op a D j H top U row x done dec name before after hempty hbefore hafter layout
  let xs := NativeEditFringes.sequence dec (DualPatchFringes.form x)
  let l := NativeEditFringes.left op name (xs.take i)
  let r := NativeEditFringes.right op name (xs.drop (i + before.length))
  have edges := native_good_empty_context_edges a.R (widths U) (sideBase U H row)
    bo bn before.length after.length dec name op d (spelling L') (fun _ => false)
  have edges' : edgeCells a.R (widths U) (sideBase U H row) bo before.length
        (spelling L') (fun _ => false) d l r ∧
      edgeCells a.R (widths U) (sideBase U H row) bn after.length
        (spelling L') (fun _ => false) d l r := by
    simpa [xs, l, r, hempty, NativeEditFringes.sequence, DualPatchFringes.form,
      NativeEditFringes.left, NativeEditFringes.right, NativeEditFringes.wire,
      MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info] using edges
  have scratchIds : ∀ id, id ∈ one l ++ one r → widths U + id < scratch U := by
    intro id hid
    have : False := by
      simpa [hempty, xs, l, r, NativeEditFringes.sequence, DualPatchFringes.form,
        NativeEditFringes.left, NativeEditFringes.right, NativeEditFringes.wire,
        MeasuredParseEndpoints.descriptor, MeasuredParseEndpoints.info,
        NativeRunBoundaries.one] using hid
    exact this.elim
  let lay : NativeGoodCanonicalPreparedPatchInput.Layout op a D j H top U row x done dec name
      i bo bn before after (spelling L') (fun _ => false) d := {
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
    controls := ⟨edges'.1, edges'.2, scratchIds⟩
  }
  exact native_good_canonical_prepared_patch_input ops ts L parseNames e i bo bn u d L' window
    op a D j H top U row x done dec name before after hbefore hafter lay
