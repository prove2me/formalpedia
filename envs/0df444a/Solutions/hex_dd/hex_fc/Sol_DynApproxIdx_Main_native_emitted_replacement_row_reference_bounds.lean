-- Prove2me | solution 1 for DynApproxIdx.Main.native_emitted_replacement_row_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:30:15.134769+00:00
-- url     : https://prove2.me/submissions/889cdf05-0058-4910-95ae-1911762558ef

import Definitions.hex_21.hex_38.Def_DynApproxIdx_Main_NativeEmittedReplacementRowReferenceBounds
import Theorems.hex_22.hex_be.Thm_DynApproxIdx_Main_native_packed_row_reference_bounds

open DynApproxIdx.Main.NativeEmittedReplacementRowReferenceBounds
open DynApproxIdx.Main.NativeExecuteEditLayer
open DynApproxIdx.Main.NativeFinishEditPatch
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.NativePackedRowReferenceBounds

theorem solution : DynApproxIdx.Main.NativeEmittedReplacementRowReferenceBounds.Spec := by
  intro bits p b wo wn root s d hem
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    spells b.L'' b.newIDs p.patch.new ∧ _ ∧ _ ∧ _ ∧ _ at hem
  have hspell := hem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact DynApproxIdx.Main.native_packed_row_reference_bounds b.newTable b.newRows b.L''
    p.patch.new (by simpa [RelayData.newIDs] using hspell)
