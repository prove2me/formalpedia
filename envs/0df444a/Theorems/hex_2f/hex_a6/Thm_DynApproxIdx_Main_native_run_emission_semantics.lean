-- Prove2me | Theorems.hex_2f.hex_a6.Thm_DynApproxIdx_Main_native_run_emission_semantics
-- name    : DynApproxIdx.Main.native_run_emission_semantics
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T14:39:21.151591+00:00
-- url     : https://prove2.me/theorems/2fa6c1b2-2bed-5190-a6e4-82f6958d7a26
-- title:
--   Relate run-boundary emission to full run compression
-- statement:
--   The local run-pass emitter's merge of the middle and its two retained edge runs equals ordinary run compression after restoring both boundary symbols at their stored multiplicities.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; run-compression boundary correctness for local patch emission.

import Definitions.hex_11.hex_03.Def_DynApproxIdx_Main_NativeRunEmissionSemantics

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunEmissionSemantics

theorem native_run_emission_semantics : NativeRunEmissionSemantics.Spec := by sorry
end DynApproxIdx.Main
