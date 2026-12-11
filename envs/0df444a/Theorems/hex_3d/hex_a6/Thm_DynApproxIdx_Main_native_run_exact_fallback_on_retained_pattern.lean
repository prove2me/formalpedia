-- Prove2me | Theorems.hex_3d.hex_a6.Thm_DynApproxIdx_Main_native_run_exact_fallback_on_retained_pattern
-- name    : DynApproxIdx.Main.native_run_exact_fallback_on_retained_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:04:52.775571+00:00
-- url     : https://prove2.me/theorems/3da63d92-004f-531b-878d-0f9c6ec9f6a5
-- title:
--   Run exact query fallback after the pattern has already been consumed
-- statement:
--   The word-RAM invokes the exact snapshot and search on the retained raw pattern. It preserves any remaining input and the surrounding heap and returns the precise output for all query kinds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_14.hex_6b.Def_DynApproxIdx_Main_NativeRunStoredFallback

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunStoredFallback

theorem native_run_exact_fallback_on_retained_pattern : NativeRunStoredFallback.Spec := by sorry
end DynApproxIdx.Main
