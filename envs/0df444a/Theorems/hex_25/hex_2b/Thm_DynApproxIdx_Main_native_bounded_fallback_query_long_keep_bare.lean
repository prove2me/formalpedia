-- Prove2me | Theorems.hex_25.hex_2b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_long_keep_bare
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_long_keep_bare
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T18:06:45.191133+00:00
-- url     : https://prove2.me/theorems/252b9b05-be20-545b-b2e2-c26ee7f39b43
-- title:
--   Oversized query drains without snapshot premises
-- statement:
--   Given only the bounded query reader's input and an oversized pattern, the fallback RAM program consumes the input, returns the empty answer, and preserves every heap cell at index at least 128. No snapshot representation for the oversized pattern is needed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_45.hex_0e.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeepBare

namespace DynApproxIdx.Main
open RangeTree.RAM

theorem native_bounded_fallback_query_long_keep_bare : NativeBoundedFallbackQueryLongKeepBare.Spec := by sorry
end DynApproxIdx.Main
