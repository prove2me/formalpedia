-- Prove2me | Theorems.hex_0e.hex_20.Thm_Kakeya_exists_threshold_weights
-- name    : Kakeya.exists_threshold_weights
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:38:43.921665+00:00
-- url     : https://prove2.me/theorems/0e20aaf4-b928-5b62-bd5a-886677ab3594
-- title:
--   exists threshold weights — exists threshold weights
-- statement:
--   For every real $d<2$, construct positive constants $\delta,\rho$ with $\rho<1$ and weights $c_k=\delta\rho^kk$ satisfying $\sum_k c_k\le1/4$ and $c_k^2 2^{k(2-d)}/k=\delta^2k$ for $k\ge1$. The sum is taken with the extended-nonnegative-real normalization used in the covering argument.
--
--   **Formalization Note** This is the `Kakeya.exists_threshold_weights` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 132–183. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

lemma Kakeya.exists_threshold_weights (d : ℝ) (hd : d < 2) :
    ∃ (δ ρ : ℝ) (c : ℕ → ℝ), 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ k : ℕ, c k = δ * ρ ^ k * k) ∧
      (∑' k : ℕ, ENNReal.ofReal (c k)) ≤ 1 / 4 ∧
      (∀ k : ℕ, 1 ≤ k → c k ^ 2 * (2 : ℝ) ^ ((k : ℝ) * (2 - d)) / k = δ ^ 2 * k) := by sorry
