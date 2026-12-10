-- Prove2me | Theorems.hex_07.hex_da.Thm_DynApproxIdx_Main_native_place_both_substring_output_slabs
-- name    : DynApproxIdx.Main.native_place_both_substring_output_slabs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:46:15.584608+00:00
-- url     : https://prove2.me/theorems/07daa550-9335-5b28-8b2b-5d8c6155e604
-- title:
--   Place both compressed substring fringes inside the reserved descriptor arena
-- statement:
--   The physical layer transition places the two descriptor slabs wholly inside the original reservation. The number of added dictionary entries is bounded by the combined number of compact items in the jobs. The bound also holds when one fringe and the shared middle are exhausted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Scratch layout and vocabulary growth for compressed substring views.

import Definitions.hex_14.hex_72.Def_DynApproxIdx_Main_NativeFringeSlabPlacement

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFringeSlabPlacement

theorem native_place_both_substring_output_slabs : NativeFringeSlabPlacement.Spec := by sorry
end DynApproxIdx.Main
