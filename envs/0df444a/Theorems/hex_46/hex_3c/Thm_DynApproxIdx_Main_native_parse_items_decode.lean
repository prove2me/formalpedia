-- Prove2me | Theorems.hex_46.hex_3c.Thm_DynApproxIdx_Main_native_parse_items_decode
-- name    : DynApproxIdx.Main.native_parse_items_decode
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T13:59:55.47378+00:00
-- url     : https://prove2.me/theorems/463c6275-47c2-56ac-80bf-5891812bccb3
-- title:
--   Track represented symbols through run and half-compression items
-- statement:
--   For a duplicate-free vocabulary and a list of input IDs spelling symbols, the numeric pass's run or half-compression items represent exactly the symbols produced by that compression step. In the half pass, the supplied side bits agree with membership in the selected symbol class.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; correctness of the run-compression and shared half-compression formation rules.

import Definitions.hex_4c.hex_9f.Def_DynApproxIdx_Main_NativeParseItemsDecode

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseItemsDecode

theorem native_parse_items_decode : NativeParseItemsDecode.Spec := by sorry
end DynApproxIdx.Main
