-- Prove2me | Theorems.hex_29.hex_6d.Thm_DynApproxIdx_Main_native_save_and_restore_fixed_scale_query_header
-- name    : DynApproxIdx.Main.native_save_and_restore_fixed_scale_query_header
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:23:31.389992+00:00
-- url     : https://prove2.me/theorems/296d5706-00e7-52f4-b136-4fcd4c0b0d55
-- title:
--   Save and restore the decoded fixed-scale query
-- statement:
--   Two native commands save the raw pattern size and query kind and restore the four arguments of the exact fallback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7d.hex_93.Def_DynApproxIdx_Main_NativeQueryInputHeader

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryInputHeader

theorem native_save_and_restore_fixed_scale_query_header : NativeQueryInputHeader.Spec := by sorry
end DynApproxIdx.Main
