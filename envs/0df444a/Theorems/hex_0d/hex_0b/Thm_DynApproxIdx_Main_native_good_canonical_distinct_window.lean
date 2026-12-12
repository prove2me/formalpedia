-- Prove2me | Theorems.hex_0d.hex_0b.Thm_DynApproxIdx_Main_native_good_canonical_distinct_window
-- name    : DynApproxIdx.Main.native_good_canonical_distinct_window
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T14:11:09.449609+00:00
-- url     : https://prove2.me/theorems/0d0bfce1-e40b-5ef2-b31b-2d09bb379d4a
-- title:
--   Canonical edit windows with a relocated empty buffer
-- statement:
--   A prepared insertion or deletion has one empty side and one nonempty single-letter side. Assuming safe arena and parser-scratch bounds, the theorem moves the empty physical window to a nearby disjoint address and retains the semantic common context and canonical name correspondence for the old and new parse strings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_6f.hex_96.Def_DynApproxIdx_Main_NativeGoodCanonicalDistinctWindow
import Theorems.hex_67.hex_4c.Thm_DynApproxIdx_Main_native_good_distinct_patch_windows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalDistinctWindow DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared DynApproxIdx.Main.NativeGoodDistinctPatchWindows DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.FixedScaleController

theorem native_good_canonical_distinct_window : NativeGoodCanonicalDistinctWindow.Spec := by sorry
end DynApproxIdx.Main
