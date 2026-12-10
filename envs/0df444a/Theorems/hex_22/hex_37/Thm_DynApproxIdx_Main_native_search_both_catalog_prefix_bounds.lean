-- Prove2me | Theorems.hex_22.hex_37.Thm_DynApproxIdx_Main_native_search_both_catalog_prefix_bounds
-- name    : DynApproxIdx.Main.native_search_both_catalog_prefix_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:41:44.893684+00:00
-- url     : https://prove2.me/theorems/22372c53-15ab-5785-9430-006c6f34128a
-- title:
--   Find both physical bounds of a compact catalog prefix
-- statement:
--   The RAM computes the nonstrict and strict bounds in one interval, preserving the first bound while it searches for the second.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e2.hex_3e.Def_DynApproxIdx_Main_NativeLexPrefixBands

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeLexPrefixBands

theorem native_search_both_catalog_prefix_bounds : NativeLexPrefixBands.Spec := by sorry
end DynApproxIdx.Main
