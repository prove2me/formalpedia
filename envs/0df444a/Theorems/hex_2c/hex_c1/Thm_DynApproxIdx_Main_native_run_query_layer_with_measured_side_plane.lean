-- Prove2me | Theorems.hex_2c.hex_c1.Thm_DynApproxIdx_Main_native_run_query_layer_with_measured_side_plane
-- name    : DynApproxIdx.Main.native_run_query_layer_with_measured_side_plane
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:00:22.649333+00:00
-- url     : https://prove2.me/theorems/2cc16d37-5ff2-5a15-9378-0a18839bfa87
-- title:
--   Build a query layer with the correctly placed side plane
-- statement:
--   The word RAM interns the next query symbols, selects the correct side policy, and builds the exact measured layer using a disjoint side band.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6c.hex_b6.Def_DynApproxIdx_Main_NativeRunBridgedQueryLayer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunBridgedQueryLayer

theorem native_run_query_layer_with_measured_side_plane : NativeRunBridgedQueryLayer.Spec := by sorry
end DynApproxIdx.Main
