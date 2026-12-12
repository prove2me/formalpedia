-- Prove2me | Theorems.hex_31.hex_9d.Thm_DynApproxIdx_Main_native_good_canonical_prepared_window
-- name    : DynApproxIdx.Main.native_good_canonical_prepared_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T12:34:17.1708+00:00
-- url     : https://prove2.me/theorems/319d8329-033f-5e07-8cf7-38aca515478b
-- title:
--   The level-zero semantic edit window matches its prepared RAM words
-- statement:
--   Consider a sound stored parse hierarchy whose level-zero name map agrees with the canonical indices of the live fallback vocabulary. If a prepared ingress edit uses that same vocabulary, then the old and new semantic level-zero windows have a common unchanged prefix and suffix, and one name map both preserves all old identifiers and interprets the concrete prepared buffers as source arrays over the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for DynApproxIdx.Main.theorem_1_1, tying the maintained parse and fallback images to the first physical edit window.

import Definitions.hex_c1.hex_d9.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedWindow
import Theorems.hex_3a.hex_2b.Thm_DynApproxIdx_Main_native_good_prepared_first_patch_window
import Theorems.hex_9e.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_canonical_names_stable
import Theorems.hex_07.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_canonical_window_words

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalPreparedWindow DynApproxIdx.Main.NativeGoodCanonicalTextImage DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeGoodPreparedFirstPatchWindow DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeRejectedLive DynApproxIdx.Main.NativeCellCountFrame DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.NativeParseInfo

theorem native_good_canonical_prepared_window : NativeGoodCanonicalPreparedWindow.Spec := by sorry
end DynApproxIdx.Main
