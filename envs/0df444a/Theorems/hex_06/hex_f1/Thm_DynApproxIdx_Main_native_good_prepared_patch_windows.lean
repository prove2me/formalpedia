-- Prove2me | Theorems.hex_06.hex_f1.Thm_DynApproxIdx_Main_native_good_prepared_patch_windows
-- name    : DynApproxIdx.Main.native_good_prepared_patch_windows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T09:34:25.851186+00:00
-- url     : https://prove2.me/theorems/06f148dc-3528-5809-b02f-44723f3635b3
-- title:
--   A prepared edit determines replacement windows at every parse level
-- statement:
--   For a maintained parse hierarchy and a prepared insertion or deletion, each compressed level admits a decomposition into an unchanged prefix, the old local patch, a shared suffix, and the new local patch. The old and new window lengths grow by at most two symbols per level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, combining the levelwise edit bound with the exact prefix and suffix decomposition of a local patch.

import Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeGoodPreparedPatchWindows
import Theorems.hex_7a.hex_19.Thm_DynApproxIdx_Main_native_good_prepared_patch_schedule_bounds
import Theorems.hex_38.hex_2d.Thm_DynApproxIdx_Main_native_patch_window_coordinates

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedPatchWindows DynApproxIdx.Main.NativeGoodPreparedPatchScheduleBounds DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativePatchWindowCoordinates DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.FixedScaleController

theorem native_good_prepared_patch_windows : NativeGoodPreparedPatchWindows.Spec := by sorry
end DynApproxIdx.Main
