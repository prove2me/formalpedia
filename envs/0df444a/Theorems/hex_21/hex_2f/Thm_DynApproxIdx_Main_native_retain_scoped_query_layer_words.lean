-- Prove2me | Theorems.hex_21.hex_2f.Thm_DynApproxIdx_Main_native_retain_scoped_query_layer_words
-- name    : DynApproxIdx.Main.native_retain_scoped_query_layer_words
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T07:57:24.54989+00:00
-- url     : https://prove2.me/theorems/212ff0bb-c738-5bee-88c4-58bda443200d
-- title:
--   Retain the frame words of a scoped query layer
-- statement:
--   From the scoped layer contract, one query parse layer keeps its frame words, both cache planes, the side journal, the named descriptors and the sampled bit plane, and preserves every protected cell.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f7.hex_9d.Def_DynApproxIdx_Main_NativeRetainScopedQueryLayer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRetainScopedQueryLayer

theorem native_retain_scoped_query_layer_words : NativeRetainScopedQueryLayer.Spec := by sorry
end DynApproxIdx.Main
