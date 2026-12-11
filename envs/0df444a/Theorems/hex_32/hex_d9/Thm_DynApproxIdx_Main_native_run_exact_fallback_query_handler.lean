-- Prove2me | Theorems.hex_32.hex_d9.Thm_DynApproxIdx_Main_native_run_exact_fallback_query_handler
-- name    : DynApproxIdx.Main.native_run_exact_fallback_query_handler
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:53:05.259624+00:00
-- url     : https://prove2.me/theorems/32d942f0-c549-55c1-b7ba-ed23f153e0d6
-- title:
--   Execute a complete exact hard-query fallback after reading its raw input
-- statement:
--   The native handler consumes the actual pattern, decodes its mode, snapshots the live text and reports an exact answer. It preserves all heap outside the designated raw arrays and scratch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_cd.hex_55.Def_DynApproxIdx_Main_NativeFallbackQueryHandler

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackQueryHandler

theorem native_run_exact_fallback_query_handler : NativeFallbackQueryHandler.Spec := by sorry
end DynApproxIdx.Main
