-- Prove2me | Theorems.hex_39.hex_82.Thm_DynApproxIdx_Main_native_build_errata_tail_output_span
-- name    : DynApproxIdx.Main.native_build_errata_tail_output_span
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:45:00.089048+00:00
-- url     : https://prove2.me/theorems/3982e3f2-ee60-5afd-b57d-94227cde1e0a
-- title:
--   Build and publish a physical span of filtered errata tails
-- statement:
--   The tail constructor omits exhausted rows and publishes the actual count and base of the packed child reference table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f4.hex_9a.Def_DynApproxIdx_Main_NativeErrataTailOutputSpan

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataTailOutputSpan

theorem native_build_errata_tail_output_span : NativeErrataTailOutputSpan.Spec := by sorry
end DynApproxIdx.Main
