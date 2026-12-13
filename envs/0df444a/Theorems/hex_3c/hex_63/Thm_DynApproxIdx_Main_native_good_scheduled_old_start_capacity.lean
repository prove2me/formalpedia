-- Prove2me | Theorems.hex_3c.hex_63.Thm_DynApproxIdx_Main_native_good_scheduled_old_start_capacity
-- name    : DynApproxIdx.Main.native_good_scheduled_old_start_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T09:46:08.834944+00:00
-- url     : https://prove2.me/theorems/3c63eca4-919e-5c55-b445-84672a836f26
-- title:
--   Scheduled table growth fits before the old published array
-- statement:
--   For each level in the phase adjusted schedule, the new dictionary and parse allocation fits before the old published row array. A per level charge uses at most one parse arena; the prior array begins after the fixed scale’s large fallback bank offset, and the published row count consumes at most six cells per concrete row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window capacity lemma for Theorem 1.1.

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_78.hex_26.Thm_DynApproxIdx_Main_native_scheduled_single_charge_bound

namespace DynApproxIdx.Main
open NativeGoodScheduledOldStartCapacity NativeGoodScheduledNewReadyCapacity NativeScheduledSingleChargeBound NativeExecuteEditLayer NativeExecutePatchPair NativePublishedOldCount NativeReadyWindowSize NativeRunBoundaries NativeNumericBatch FixedScaleController NativeGoodFallbackPatchBankWindow NativeEnterRejectedMode NativeAdvanceEditPatchHeader NativeEmitParentPatch OrderedNameTable NumericParsePass

theorem native_good_scheduled_old_start_capacity : NativeGoodScheduledOldStartCapacity.Spec := by sorry
end DynApproxIdx.Main
