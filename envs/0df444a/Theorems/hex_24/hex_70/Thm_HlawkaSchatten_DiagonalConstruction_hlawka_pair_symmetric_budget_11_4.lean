-- Prove2me | Theorems.hex_24.hex_70.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_pair_symmetric_budget_11_4
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget_11_4
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:57.004964+00:00
-- url     : https://prove2.me/theorems/2470950b-65e1-56d0-920c-90de26e21a92
-- title:
--   Pair-symmetric budget at p = 11/4
-- statement:
--   Let p = 11/4 and 1/(1+34/100) ≤ A < 1. For weights (A/2, A/2, (1−A)/2, (1−A)/2), there are three nonnegative coefficients of total at most one. For every real triple x a common shift h makes the weighted q-power sum of the absolute half-differences (cᵢ(x)−h)/2 at most ∑ αⱼ |xⱼ|^q, where c is the four-row Walsh map and q = p/(p−1).
-- source:
--   https://github.com/m66se/mathematical/issues/2257

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget_11_4 (A : ℝ)
    (hA : A ∈ Set.Ico (1/(1+34/100)) 1) :
    let q : ℝ := (11/4)/(11/4-1)
    let B := 1 - A
    let w : Fin 4 → ℝ := ![A/2, A/2, B/2, B/2]
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2,
          -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
        ∑ i, w i * |(c i - h)/2| ^ q ≤ ∑ j, α j * |x j| ^ q := by sorry
