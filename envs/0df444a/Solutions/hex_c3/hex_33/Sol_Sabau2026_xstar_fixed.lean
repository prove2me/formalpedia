-- Prove2me | solution 1 for Sabau2026.xstar_fixed
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:23.575503+00:00
-- url     : https://prove2.me/submissions/fbd9f008-8541-4dd0-b7a4-2e90a4cca457

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

open Matrix in
theorem solution : W0 *ᵥ xstar + d0 = xstar ∧ ∀ i, 0 < xstar i := by
  constructor
  · ext i
    fin_cases i <;> simp [W0, xstar, d0, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · intro i
    fin_cases i <;> simp [xstar] <;> norm_num


