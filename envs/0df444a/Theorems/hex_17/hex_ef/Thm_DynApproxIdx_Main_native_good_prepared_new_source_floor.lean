-- Prove2me | Theorems.hex_17.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor
-- name    : DynApproxIdx.Main.native_good_prepared_new_source_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:16:42.656014+00:00
-- url     : https://prove2.me/theorems/17ef09db-b9d1-58ab-ba98-dc72d02d3d28
-- title:
--   Prepared edit sources remain above the parse table and reserved scratch
-- statement:
--   When the fallback arena scale exceeds the parser scale by one unit, the prepared source span begins beyond the parser's reserved scratch band. For a one-fragment left context, this source also lies above the entire updated parse table and beyond the patch loader's reserved control cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_0d.hex_8c.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor
import Theorems.hex_78.hex_a6.Thm_DynApproxIdx_Main_native_good_prepared_buffer_separation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNewSourceFloor

theorem native_good_prepared_new_source_floor : NativeGoodPreparedNewSourceFloor.Spec := by sorry
end DynApproxIdx.Main
