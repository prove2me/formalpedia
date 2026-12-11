-- Prove2me | Theorems.hex_2c.hex_99.Thm_DynApproxIdx_Main_native_copy_query_input_for_late_fallback
-- name    : DynApproxIdx.Main.native_copy_query_input_for_late_fallback
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:15:26.622459+00:00
-- url     : https://prove2.me/theorems/2c993762-1203-5fc1-8acf-33263ce5de98
-- title:
--   Retain the actual pattern for late rejection
-- statement:
--   The word RAM copies the bounded raw pattern to the canonical fallback buffer, preserving the input and both physical arrays.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRetainIngressPattern

theorem native_copy_query_input_for_late_fallback : NativeRetainIngressPattern.Spec := by sorry
end DynApproxIdx.Main
