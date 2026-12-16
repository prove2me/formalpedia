-- Prove2me | Theorems.hex_27.hex_3b.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_pair_symmetric_budget
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:34.44159+00:00
-- url     : https://prove2.me/theorems/273b0158-fbbf-5830-b0ed-cb535aa51667
-- title:
--   Shifted Hlawka budget for pair-symmetric weights
-- statement:
--   Let 2 < p < 2 + √2, q = p/(p−1), u₀ > 0, and 1/(1+u₀) ≤ A < 1. Assume (2−q)(u₀/(q−1))^(p/(p−2)) < u₀^(p−1)/((p−1)(1+u₀^(p−1))^q). For weights (A/2, A/2, (1−A)/2, (1−A)/2), there are three nonnegative coefficients of total at most one. For every real triple x a common shift h makes the weighted q-power sum of the absolute half-differences (cᵢ(x)−h)/2 at most ∑ αⱼ |xⱼ|^q, where c is the four-row Walsh map and q = p/(p−1).
-- source:
--   https://github.com/m66se/mathematical/issues/2257

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget (p u₀ A : ℝ)
    (hp : 2 < p) (hp' : p < 2 + Real.sqrt 2) (h₀ : 0 < u₀)
    (hA : A ∈ Set.Ico (1/(1+u₀)) 1)
    (hs : let q := p/(p-1)
          (2-q) * (u₀/(q-1))^(p/(p-2)) <
            u₀^(p-1) / ((p-1) * (1 + u₀^(p-1))^q)) :
    let q := p/(p-1)
    let B := 1 - A
    let w : Fin 4 → ℝ := ![A/2, A/2, B/2, B/2]
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2,
          -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
        ∑ i, w i * |(c i - h)/2| ^ q ≤ ∑ j, α j * |x j| ^ q := by sorry
