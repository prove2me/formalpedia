-- Prove2me | Theorems.hex_07.hex_19.Thm_DynApproxIdx_Main_native_edit_layer_persist
-- name    : DynApproxIdx.Main.native_edit_layer_persist
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:29:08.999688+00:00
-- url     : https://prove2.me/theorems/0719acc9-60d3-54a8-a3b0-c0ab0809f6ba
-- title:
--   Before its row commit an edit layer keeps the directory, the records below the cursor and the companion planes
-- statement:
--   If every scratch region of an edit layer (workspace, side-cache log, emitted window sources and middle buffers) lies at or above a bound hi, and the emitted records fit below U ≤ hi ≤ 68U, then the state on which the layer's row commit runs agrees with the layer's input on every cell of the directory and record area below the old cursor and on every cell in [U, hi).
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_7d.hex_83.Def_DynApproxIdx_Main_NativeEditLayerPersist

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEditLayerPersist

theorem native_edit_layer_persist : NativeEditLayerPersist.Spec := by sorry
end DynApproxIdx.Main
