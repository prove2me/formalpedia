-- Prove2me | Theorems.hex_08.hex_12.Thm_DynApproxIdx_Main_native_good_scheduled_universal_ready_after_old_no_separation
-- name    : DynApproxIdx.Main.native_good_scheduled_universal_ready_after_old_no_separation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T11:34:58.5775+00:00
-- url     : https://prove2.me/theorems/08123830-c70b-5f51-8f70-daacda1b0300
-- title:
--   Universal readiness from scheduled plan separation
-- statement:
--   For each scheduled old publication and frame, assume the new side supplies its loader input, spelling and edge semantics, handle widths, and side-plane facts. The schedule's phase-adjusted bank geometry makes the new source follow the old window limit. These data therefore imply the paired executor's universal ReadyAfterOld condition without a separate overlap callback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window readiness lemma for Theorem 1.1.

import Definitions.hex_6e.hex_44.Def_DynApproxIdx_Main_NativeGoodScheduledUniversalReadyAfterOldNoSeparation
import Theorems.hex_0c.hex_a0.Thm_DynApproxIdx_Main_native_good_scheduled_universal_ready_after_old
import Theorems.hex_c2.hex_b1.Thm_DynApproxIdx_Main_native_good_scheduled_window_separation

namespace DynApproxIdx.Main
open NativeGoodScheduledUniversalReadyAfterOldNoSeparation NativeGoodScheduledUniversalReadyAfterOld NativeGoodScheduledWindowSeparation NativeExecuteEditLayer NativeExecutePatchPair NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries NativeEnterRejectedMode NativeNumericBatch OrderedNameTable NumericParsePass NativePatchWindowLoad NativePatchEmission NativeNumericFormation

theorem native_good_scheduled_universal_ready_after_old_no_separation :
    NativeGoodScheduledUniversalReadyAfterOldNoSeparation.Spec := by sorry
end DynApproxIdx.Main
