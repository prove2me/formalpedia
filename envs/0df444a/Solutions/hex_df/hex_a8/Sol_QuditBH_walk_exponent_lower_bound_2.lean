-- Prove2me | solution 2 for QuditBH.walk_exponent_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:05:18.190735+00:00
-- url     : https://prove2.me/submissions/2f4ba9af-934c-44c4-b077-e24c4f1f5fa3

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_27.hex_61.Thm_QuditBH_walk_exponent_strict_d3

open QuditBH

theorem solution (d : Nat) (hd : 2 <= d) :
    d * d + 4 * d <= 4 * walkM d * (walkK d + 2) := by
  by_cases h2 : d = 2
  · subst h2; decide
  · have h3 := walk_exponent_strict_d3 d (by omega)
    omega
