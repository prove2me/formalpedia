-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_distinct_patch_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:18:06.103955+00:00
-- url     : https://prove2.me/submissions/beefbbef-9fd9-4bb1-bb74-44523343cd57

import Definitions.hex_90.hex_d4.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctPatchInput
import Theorems.hex_0d.hex_0b.Thm_DynApproxIdx_Main_native_good_canonical_distinct_window
import Theorems.hex_e3.hex_70.Thm_DynApproxIdx_Main_native_good_canonical_prepared_patch_input

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalDistinctPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow
open DynApproxIdx.Main.NativeGoodCanonicalPreparedPatchInput
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalDistinctPatchInput.Spec := by
  intro ops ts L parseNames e i mid parseU R B top wb row rb t T s u d words L'
    hmid hR hsep hsum hzero prepared window
  intro op a D j H parseTop U levelRow x done dec name before after hbefore hafter hLayout
  have shifted := DynApproxIdx.Main.native_good_canonical_distinct_window ops ts L parseNames e i mid parseU R B
    top wb row rb t T s u d words L' hmid hR hsep hsum hzero prepared window
  rcases shifted with ⟨bo, bn, hloc, window'⟩
  have layout := hLayout bo bn hloc
  have input := DynApproxIdx.Main.native_good_canonical_prepared_patch_input ops ts L parseNames e i bo bn u d L'
    window' op a D j H parseTop U levelRow x done dec name before after hbefore hafter layout
  exact ⟨bo, bn, hloc, input⟩
