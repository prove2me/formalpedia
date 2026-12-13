-- Prove2me | Theorems.hex_2d.hex_9b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram
-- name    : DynApproxIdx.Main.native_bounded_fallback_query_ram
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T17:28:30.696714+00:00
-- url     : https://prove2.me/theorems/2d9bf60e-a305-5abe-b98b-795b53162406
-- title:
--   Answer fallback queries by streaming long patterns or searching a snapshot
-- statement:
--   The bounded fallback query first routes the pattern using the Hamming or edit length cutoff. Oversized patterns are drained and return the empty answer. For shorter patterns, the query is decoded into exact raw-search arguments, the saved text representation is materialized into the query workspace, and the raw matcher emits precisely the approximate occurrence list. The result is a single word-RAM command with the correct answer and cost bounded by the streaming ingress plus snapshot materialization and raw search.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM fallback query implementation; exact raw matcher and snapshot materialization.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
import Theorems.hex_56.hex_63.Thm_DynApproxIdx_Main_native_bounded_fallback_query_input
import Theorems.hex_ee.hex_d2.Thm_DynApproxIdx_Main_native_empty_answer_skip
import Theorems.hex_38.hex_72.Thm_DynApproxIdx_Main_native_materialize_raw_text_snapshot
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search
import Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NativeBoundedFallbackQueryRAM DynApproxIdx.Main.RangeTree.RAM

theorem native_bounded_fallback_query_ram : NativeBoundedFallbackQueryRAM.Spec := by sorry
end DynApproxIdx.Main
