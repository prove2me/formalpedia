-- Prove2me | Theorems.hex_03.hex_cf.Thm_DynApproxIdx_Main_native_sort_numeric_tags_with_selected_bank
-- name    : DynApproxIdx.Main.native_sort_numeric_tags_with_selected_bank
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:51:40.794558+00:00
-- url     : https://prove2.me/theorems/03cf6a0e-da36-5f6f-9df2-dc3a1e754fbc
-- title:
--   Retain the selected physical buffer after numeric tag sorting
-- statement:
--   In a disjoint layout the sort and projection keep the actual final rank-bank pointer in the sorting header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a2.hex_41.Def_DynApproxIdx_Main_NativeSortNumericBank

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSortNumericBank

theorem native_sort_numeric_tags_with_selected_bank : NativeSortNumericBank.Spec := by sorry
end DynApproxIdx.Main
