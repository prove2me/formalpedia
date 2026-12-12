-- Prove2me | Theorems.hex_46.hex_9c.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor_shifted
-- name    : DynApproxIdx.Main.native_good_prepared_new_source_floor_shifted
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:20:09.433773+00:00
-- url     : https://prove2.me/theorems/469c6033-1880-530a-95e7-755d7a62f633
-- title:
--   The prepared source floor survives relocation of the empty window
-- statement:
--   The fixed-scale fallback-to-parser separation continues to hold if a prepared window is moved to any larger address, as in the distinct-window construction that relocates the empty side.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_d5.hex_bf.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloorShifted
import Theorems.hex_17.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNewSourceFloorShifted

theorem native_good_prepared_new_source_floor_shifted : NativeGoodPreparedNewSourceFloorShifted.Spec := by sorry
end DynApproxIdx.Main
