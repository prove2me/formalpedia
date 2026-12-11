-- Prove2me | Theorems.hex_26.hex_51.Thm_DynApproxIdx_Main_native_raw_tree_count_from_spelling
-- name    : DynApproxIdx.Main.native_raw_tree_count_from_spelling
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T08:12:26.59038+00:00
-- url     : https://prove2.me/theorems/265142f6-f2be-54ef-aa62-f2cce99ae336
-- title:
--   A sound raw base tree spelling a text counts its letters
-- statement:
--   If a sound raw base tree's entries spell a text over a vocabulary, its stored leaf count equals the text length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9b.hex_46.Def_DynApproxIdx_Main_NativeRawTreeCount

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawTreeCount

theorem native_raw_tree_count_from_spelling : NativeRawTreeCount.Spec := by sorry
end DynApproxIdx.Main
