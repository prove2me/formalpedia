-- Prove2me | Theorems.hex_00.hex_64.Thm_DynApproxIdx_Main_native_fallback_query_operation
-- name    : DynApproxIdx.Main.native_fallback_query_operation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:32:52.599684+00:00
-- url     : https://prove2.me/theorems/0064e774-62e9-5384-8528-a9cd876553ee
-- title:
--   A residual query in the fallback mode answers correctly and keeps the fallback image
-- statement:
--   In the fallback mode of the installed fixed-scale machine, a residual query handed to the query slot runs the exact fallback, completes with a correct answer within the space bound, and leaves the fallback image of the same text for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_93.hex_27.Def_DynApproxIdx_Main_NativeFallbackQueryOperation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackQueryOperation

theorem native_fallback_query_operation : NativeFallbackQueryOperation.Spec := by sorry
end DynApproxIdx.Main
