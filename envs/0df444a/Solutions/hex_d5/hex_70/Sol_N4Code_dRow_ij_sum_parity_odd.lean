-- Prove2me | solution 1 for N4Code.dRow_ij_sum_parity_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:57.86597+00:00
-- url     : https://prove2.me/submissions/3abf2372-135e-4d88-a1df-ccd2593a8d11

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_58.hex_d3.Thm_N4Code_dRow_ij_sum_parity
import Theorems.hex_d8.hex_90.Thm_N4Code_not_even_of_odd
import Theorems.hex_eb.hex_ac.Thm_N4Code_odd_of_not_even


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    Odd (dRow C i y + dRow C j y) ↔ Odd (hammingDist (row C i) (row C j)) := by
  constructor
  · intro hodd
    exact odd_of_not_even (fun heven =>
      not_even_of_odd hodd ((dRow_ij_sum_parity C i j y).mpr heven))
  · intro hodd
    exact odd_of_not_even (fun heven =>
      not_even_of_odd hodd ((dRow_ij_sum_parity C i j y).mp heven))
end N4Code
