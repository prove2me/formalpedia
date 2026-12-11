-- Prove2me | Theorems.hex_23.hex_4e.Thm_DynApproxIdx_Main_native_parse_levels_grow
-- name    : DynApproxIdx.Main.native_parse_levels_grow
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:19:01.316996+00:00
-- url     : https://prove2.me/theorems/234eef80-4c54-5e35-bf2c-6d92f80ffa80
-- title:
--   The persistent parse survives advancing its cursor over untouched memory
-- statement:
--   If the placed records lie above the directory, the persistent parse holds at any larger cursor within the record area for any memory that agrees on the directory and record area below the old cursor and on the companion records of both arenas.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_35.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsGrow

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsGrow

theorem native_parse_levels_grow : NativeParseLevelsGrow.Spec := by sorry
end DynApproxIdx.Main
