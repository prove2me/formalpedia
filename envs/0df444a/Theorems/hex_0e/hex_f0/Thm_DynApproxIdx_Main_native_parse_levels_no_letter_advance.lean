-- Prove2me | Theorems.hex_0e.hex_f0.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_advance
-- name    : DynApproxIdx.Main.native_parse_levels_no_letter_advance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T21:49:40.303459+00:00
-- url     : https://prove2.me/theorems/0ef0cb68-b8ae-5f0e-b485-5142fe4ef9bf
-- title:
--   A repaired parse image preserves the non-letter key invariant
-- statement:
--   Strengthen the persistent parse image with a level-by-level restriction that stored labels are power or pair keys. When a real parse level is replaced by the local measured splice of its old dictionary and compiled replacement rows, the updated image and every mode's high-water bound survive, and the non-letter restriction remains true at the changed level and every untouched level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main
open DynBrooks FixedScaleController DirectoryParseRepair NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM NativeParseLevels NativeParseLevelsAdvance NativeParseLevelsSoundAdvance NativeEditLayerNoLetter NativeParseLevelsNoLetter NativeParseLevelsSound

theorem native_parse_levels_no_letter_advance : NativeParseLevelsNoLetter.Spec := by sorry
end DynApproxIdx.Main
