-- Prove2me | Theorems.hex_21.hex_0d.Thm_MathFin_exists_pos_separating_of_cone_disjoint_simplex
-- name    : MathFin.exists_pos_separating_of_cone_disjoint_simplex
-- status  : Proved
-- author  : @raphaelrrcoelho
-- created : 2026-12-01T09:58:35.208916+00:00
-- url     : https://prove2.me/theorems/210da7d8-8ff0-5f22-8025-25eccbc923c0
-- title:
--   Strictly positive state prices from separation of a cone and the probability simplex
-- statement:
--   Let $C$ be a closed convex cone of payoff vectors on a finite state space $I$. Suppose $C$ contains no probability vector. There are weights $q_i>0$ in every state such that
--   $$\sum_{i\in I} q_i v_i\le 0 \qquad (v\in C).$$
--   If $C$ is the linear space of attainable gains, both $v$ and $-v$ belong to it. The resulting functional therefore prices every attainable gain at zero. This is the separation step in MathFin’s finite-state fundamental theorem of asset pricing.
--
--   Lean formalization by Raphael Coelho in [MathFin](https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L102-L133). [Software citation](https://doi.org/10.5281/zenodo.20477781).
-- source:
--   https://github.com/formal-applied-math/formal-mathfin/blob/f8477b531700eee29b1f16cc1922bed3bd6b447c/MathFin/Pricing/Duality/ConvexDuality.lean#L102-L133

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem MathFin.exists_pos_separating_of_cone_disjoint_simplex
    {ι : Type*} [Fintype ι]
    (C : Set (ι → ℝ)) (hCconv : Convex ℝ C) (hCclosed : IsClosed C)
    (hCcone : ∀ ⦃x⦄, x ∈ C → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ C)
    (hdisj : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → v ∉ C) :
    ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ v ∈ C, ∑ i, q i * v i ≤ 0 := by sorry
