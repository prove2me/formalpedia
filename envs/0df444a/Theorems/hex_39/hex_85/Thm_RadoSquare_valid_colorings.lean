-- Prove2me | Theorems.hex_39.hex_85.Thm_RadoSquare_valid_colorings
-- name    : RadoSquare.valid_colorings
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T02:05:45.567933+00:00
-- url     : https://prove2.me/theorems/39853872-94aa-5891-8419-665aee4eb8a2
-- title:
--   Classification and exact count of colorings below the Rado square threshold
-- statement:
--   Fix an integer $b\ge 4$. A two-coloring of $1,\ldots,b^2-1$ is valid if it has no monochromatic solution of $x+by=bz$ with $x,y,z$ pairwise distinct. It is valid exactly when all multiples of $b$ have one common color and all nonmultiples have the opposite color except at
--   $$b-1,\quad b^2-1,\quad \text{and, for odd }b,\quad (b^2-1)/2.$$
--   Each exception may be colored independently. There are exactly $8$ valid colorings for even $b$ and $16$ for odd $b$, with both colors labeled.
--
--   The characterization concerns restrictions of arbitrary functions on the natural numbers. Only for counting, the function is required to be false outside this interval, so each restricted coloring contributes once. This formalizes [Towell, v3, Proposition 15 and Corollary 17](https://doi.org/10.5281/zenodo.20636185), pp. 9–11, with substantial OpenAI Codex assistance.
-- source:
--   Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado Numbers, v3, §4.2, Proposition 15 (pp. 9–10) and Corollary 17 (p. 11), https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0). Lean formalization with OpenAI Codex assistance.

import Mathlib

theorem RadoSquare.valid_colorings (b : ℕ) (hb : 4 ≤ b) :
    let good := fun c : ℕ → Bool =>
      ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
        z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        x + b * y = b * z ∧ c x = c y ∧ c y = c z
    (∀ c : ℕ → Bool, good c ↔ ∀ n ∈ Set.Ico 1 (b ^ 2),
      (b ∣ n → c n = c b) ∧
      (c n = c b → b ∣ n ∨ n + 1 = b ∨ n + 1 = b ^ 2 ∨ 2 * n + 1 = b ^ 2)) ∧
    {c : ℕ → Bool | good c ∧ ∀ n : ℕ, n ∉ Set.Ico 1 (b ^ 2) → c n = false}.ncard =
      if b % 2 = 0 then 8 else 16 := by sorry
