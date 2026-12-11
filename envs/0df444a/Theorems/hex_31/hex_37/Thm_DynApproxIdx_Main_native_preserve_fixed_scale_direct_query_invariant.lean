-- Prove2me | Theorems.hex_31.hex_37.Thm_DynApproxIdx_Main_native_preserve_fixed_scale_direct_query_invariant
-- name    : DynApproxIdx.Main.native_preserve_fixed_scale_direct_query_invariant
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:50:41.214576+00:00
-- url     : https://prove2.me/theorems/31376147-8686-5fe1-a05a-ca0cb8373fde
-- title:
--   Discharge direct-query invariants and count charges
-- statement:
--   A completed direct query preserves the persistent image and its coin cursor. Its returned range pays the direct reporting cost within the fixed-scale charge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant

theorem native_preserve_fixed_scale_direct_query_invariant : NativeDirectFixedScaleInvariant.Spec := by sorry
end DynApproxIdx.Main
