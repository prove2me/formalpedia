-- Prove2me | Theorems.hex_3a.hex_2b.Thm_DynApproxIdx_Main_native_good_prepared_first_patch_window
-- name    : DynApproxIdx.Main.native_good_prepared_first_patch_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T10:09:34.062153+00:00
-- url     : https://prove2.me/theorems/3a2b2ba3-e275-5f8a-bae2-4a043508e96c
-- title:
--   The prepared raw buffers realize the semantic edit window at level zero
-- statement:
--   At the first parse level, the old and new texts share an unchanged prefix and suffix around the one-character edit. The prepared RAM buffers store the corresponding old and new windows as repeated identifier, unit-width, zero-side triples.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the prepared raw edit buffers to the level-zero semantic parse patch.

import Definitions.hex_e7.hex_af.Def_DynApproxIdx_Main_NativeGoodPreparedFirstPatchWindow
import Theorems.hex_06.hex_f1.Thm_DynApproxIdx_Main_native_good_prepared_patch_windows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow DynApproxIdx.Main.NativeGoodPreparedPatchWindows DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeGoodTextPatchSchedule DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

theorem native_good_prepared_first_patch_window : NativeGoodPreparedFirstPatchWindow.Spec := by sorry
end DynApproxIdx.Main
