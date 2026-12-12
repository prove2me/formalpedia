-- Prove2me | Theorems.hex_38.hex_2d.Thm_DynApproxIdx_Main_native_patch_window_coordinates
-- name    : DynApproxIdx.Main.native_patch_window_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T09:29:04.014023+00:00
-- url     : https://prove2.me/theorems/382d10e8-3454-52c1-9e61-fe857ce2520b
-- title:
--   Semantic patch windows expose their shared prefix and suffix
-- statement:
--   Any local parse patch that transforms one token sequence into another determines the exact shared prefix and suffix, the old and new window bounds, and the length change.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, connecting the localized parse patch to its physical patch-window coordinates.

import Definitions.hex_36.hex_da.Def_DynApproxIdx_Main_NativePatchWindowCoordinates

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchWindowCoordinates DynApproxIdx.Main.LocalParseSplice

theorem native_patch_window_coordinates : NativePatchWindowCoordinates.Spec := by sorry
end DynApproxIdx.Main
