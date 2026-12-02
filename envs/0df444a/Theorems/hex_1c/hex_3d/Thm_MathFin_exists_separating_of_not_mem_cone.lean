-- Prove2me | Theorems.hex_1c.hex_3d.Thm_MathFin_exists_separating_of_not_mem_cone
-- name    : MathFin.exists_separating_of_not_mem_cone
-- status  : Proved
-- author  : @raphaelrrcoelho
-- created : 2026-12-01T09:58:35.047294+00:00
-- url     : https://prove2.me/theorems/1c3d43c1-b98e-5c92-b26a-df0095d019a0
-- title:
--   Separating a rejected position from a closed convex cone
-- statement:
--   Let $C$ be a closed convex cone containing zero in a finite-dimensional payoff space $\mathbb R^I$. For each $x_0\notin C$ there is a vector $p$ such that
--   $$\sum_i p_i v_i\le 0 \quad(v\in C),\qquad \sum_i p_i(x_0)_i>0.$$
--   MathFin applies this lemma to the acceptance cone of a coherent risk measure. The application uses monotonicity to obtain nonnegative coordinates and normalizes the separator to a probability vector.
--
--   Lean formalization by Raphael Coelho in [MathFin](https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L141-L159). [Software citation](https://doi.org/10.5281/zenodo.20477781).
-- source:
--   https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L141-L159

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem MathFin.exists_separating_of_not_mem_cone
    {ι : Type*} [Fintype ι] (C : Set (ι → ℝ))
    (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hCcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ C)
    (h0 : (0 : ι → ℝ) ∈ C) {x₀ : ι → ℝ} (hx₀ : x₀ ∉ C) :
    ∃ p : ι → ℝ, (∀ v ∈ C, ∑ i, p i * v i ≤ 0) ∧ 0 < ∑ i, p i * x₀ i := by sorry
