-- Prove2me | Theorems.hex_15.hex_33.Thm_DynApproxIdx_Main_native_bind_separated_query_side_planes
-- name    : DynApproxIdx.Main.native_bind_separated_query_side_planes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:53:33.937519+00:00
-- url     : https://prove2.me/theorems/153360bb-d4e2-5bf9-95d9-ea9ed003882a
-- title:
--   Bind separate sampler and measured query-side planes
-- statement:
--   The native binder prepares the low sampler side band and a distinct high band accepted by the measured builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeBindBridgedQueryLayout

theorem native_bind_separated_query_side_planes : NativeBindBridgedQueryLayout.Spec := by sorry
end DynApproxIdx.Main
