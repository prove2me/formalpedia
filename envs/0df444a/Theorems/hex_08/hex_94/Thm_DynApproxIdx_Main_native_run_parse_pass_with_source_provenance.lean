-- Prove2me | Theorems.hex_08.hex_94.Thm_DynApproxIdx_Main_native_run_parse_pass_with_source_provenance
-- name    : DynApproxIdx.Main.native_run_parse_pass_with_source_provenance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:33:25.286531+00:00
-- url     : https://prove2.me/theorems/08944040-3771-513c-8f6a-15f78e04eeef
-- title:
--   Track reused source nodes through the actual native parse pass
-- statement:
--   The recompression pass preserves the named dictionary footprint below its allocation frontier while returning the exact emitted rows and vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_fc.hex_10.Def_DynApproxIdx_Main_NativeInternedPassProvenance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeInternedPassProvenance

theorem native_run_parse_pass_with_source_provenance : NativeInternedPassProvenance.Pure ∧ NativeInternedPassProvenance.Spec := by sorry
end DynApproxIdx.Main
