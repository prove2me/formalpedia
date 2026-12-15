-- Prove2me | solution 1 for LangtonsAnt.two_black_cells_origin
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:42.481678+00:00
-- url     : https://prove2.me/submissions/28884054-1a9f-4a48-95db-6e22006d9481

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_39.hex_1b.Thm_LangtonsAnt_check0_sound
import Theorems.hex_e7.hex_72.Thm_LangtonsAnt_first_cell
import Theorems.hex_5b.hex_d9.Thm_LangtonsAnt_two_cells_reduction

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (a b : Cell) (hab : a ≠ b) : Good [a, b] :=
  two_cells_reduction ⟨.mm, check0_sound hB⟩ (first_cell hB hN hF) a b hab
