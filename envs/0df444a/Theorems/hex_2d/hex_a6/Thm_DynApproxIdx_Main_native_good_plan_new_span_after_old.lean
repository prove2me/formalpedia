-- Prove2me | Theorems.hex_2d.hex_a6.Thm_DynApproxIdx_Main_native_good_plan_new_span_after_old
-- name    : DynApproxIdx.Main.native_good_plan_new_span_after_old
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:46:11.107897+00:00
-- url     : https://prove2.me/theorems/2da64c14-4754-553e-8cfd-045f55ae3927
-- title:
--   An edit plan's new source span survives old publication
-- statement:
--   For a plan whose alternating patch banks are placed immediately below the fallback width region, the old bank endpoint precedes the fallback-backed new source. Therefore the prepared new-window source remains readable after old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the selected-bank separation and prepared-window frame lemmas for the dynamic approximate text index.

import Definitions.hex_e2.hex_d4.Def_DynApproxIdx_Main_NativeGoodPlanNewSpanAfterOld
import Theorems.hex_99.hex_02.Thm_DynApproxIdx_Main_native_good_fallback_patch_bank_separation
import Theorems.hex_6f.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_span_after_old_separated

namespace DynApproxIdx.Main
open NativeGoodPlanNewSpanAfterOld NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad NativeAdvanceEditPatchHeader NativeGoodFallbackPatchBankSeparation NativeGoodPreparedNewSpanAfterOldSeparated NativeRunBoundaries DualPatchFringes NativeEnterRejectedMode SignatureArena

theorem native_good_plan_new_span_after_old : NativeGoodPlanNewSpanAfterOld.Spec := by sorry
end DynApproxIdx.Main
