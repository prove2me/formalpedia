-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_compiler_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T16:18:20.969353+00:00
-- url     : https://prove2.me/submissions/521a82a8-72dd-464c-acca-77d91e386ef0

import Definitions.hex_7d.hex_0e.Def_DynApproxIdx_Main_NativeGoodEmptyCompilerInput
import Theorems.hex_e0.hex_d7.Thm_DynApproxIdx_Main_native_good_canonical_prepared_empty_context_input

open DynApproxIdx.Main.NativeGoodEmptyCompilerInput
open DynApproxIdx.Main.NativeGoodCanonicalPreparedEmptyContextInput
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.MeasuredSpliceCompanion
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.FixedScaleController (PassRow rowAddress)
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.PreparedParseContexts
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeGoodEmptyCompilerInput.Spec := by
  intro ops ts L parseNames e i bo bn u d L' window
  intro fwR B fwTop wb rawRow rb t T s words prepared
  intro arenas D H parseTop U rows xs dones decs names image hH hx hD hHmem hUmem
    a hiFit holdFit hnewFit hOldBand hNewBand hOldAway hNewAway hDisjoint
  let row := rows 0
  let done := doneAt ops dones 0
  have hl : 0 < H := hH
  rcases image.1.1.levels 0 hl with
    ⟨enough, cap, lim, height, extent, gap, plane, upper, bottom,
      stored, dictionary, tree, ready, measured, faithful⟩
  have control : windowData U row D 0 H i e.oldLength e.newLength bo bn d.mem := by
    refine ⟨hD, hHmem, hUmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact prepared.controls.1
    · exact prepared.controls.2.1
    · exact prepared.controls.2.2.1
    · exact prepared.controls.2.2.2.2
    · exact prepared.buffers.1
    · exact prepared.buffers.2.1
    · simpa [row, done] using stored
  let layout : NativeGoodCanonicalPreparedEmptyContextInput.Layout
      (ops 0) a D 0 H parseTop U row none done (decs 0) (names 0)
      i bo bn (List.replicate e.oldLength (u.mem 56))
      (List.replicate e.newLength (u.mem 56)) (spelling L') (fun _ => false) d := {
    control := by simpa using control
    arena := enough
    ordinal := hl
    directory := image.1.1.directory
    sourceFloor := image.1.1.sourceFloor
    sourceCapacity := cap
    heapLimit := lim
    height := height
    plane := plane
    levelFit := hiFit
    oldFit := by simpa using holdFit
    newFit := by simpa using hnewFit
    extent := extent
    planeGap := gap
    upperBits := upper
    bottomBits := bottom
    dictionary := by simpa [a, row, done, hx] using dictionary
    tree := by simpa [a, row, done, hx] using tree
    ready := by simpa [a, row, done, hx] using ready
    measured := by simpa [a, row, done, hx] using measured
    faithful := by simpa [hx] using faithful
    oldWindow := hOldBand
    newWindow := hNewBand
    oldBeyond := hOldAway
    newBeyond := hNewAway
    disjoint := by
      intro z hz
      simpa using hDisjoint z (by simpa using hz)
  }
  refine ⟨done, ?_⟩
  exact native_good_canonical_prepared_empty_context_input ops ts L parseNames e i bo bn u d L'
    window (ops 0) a D 0 H parseTop U row none done (decs 0) (names 0)
    (List.replicate e.oldLength (u.mem 56)) (List.replicate e.newLength (u.mem 56))
    rfl rfl rfl layout
