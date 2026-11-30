-- Prove2me | Theorems.hex_12.hex_63.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_model_admissible
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_model_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:51.931894+00:00
-- url     : https://prove2.me/theorems/1263ab13-3747-517b-956e-c744e58e34dd
-- title:
--   The interval uncertainty model is closed, lies in the simplex, and is nonempty iff the bounds bracket 1
-- statement:
--   The interval uncertainty model (b) of Section 13.2.1 satisfies the standing assumptions of the robust Bellman recursion: it is a closed set of probability distributions. It is nonempty exactly when the bounds admit a distribution.
--
--   Let $\underline p,\overline p\in\mathbb R^n$ satisfy $0\le\underline p\le\overline p$ componentwise. The bounds need not sum to one. Consider the interval model
--
--   $$
--   \mathcal P=\Big\{p\in\mathbb R^n:\ \underline p\le p\le\overline p,\ \sum_{j=1}^n p(j)=1\Big\}.
--   $$
--
--   Then:
--
--   1. $\mathcal P$ is closed;
--   2. $\mathcal P\subseteq\Delta_n$, the standard simplex;
--   3. $\mathcal P\neq\emptyset$ if and only if
--   $$
--   \sum_j\underline p(j)\ \le\ 1\ \le\ \sum_j\overline p(j).
--   $$
--
--   Section 13.2.1 requires every uncertainty set $\mathcal P^a_{ti}$ to be a nonempty closed subset of $\Delta_n$ "for technical reasons", and Theorem 13.3.1 relies on this. The lemma gives the exact condition under which an interval model, for example one obtained by projecting a likelihood set onto the coordinate axes (Example 13.2.1), is admissible.
--
--   **Formalization Note.** $\mathcal P$ is introduced by `let`. The simplex is Mathlib's `stdSimplex ℝ (Fin n)`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', item (b) (interval model) and the standing assumption that the sets P^a_{ti} are nonempty and closed, pp. 347-348; Example 13.2.1. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_model_admissible {n : ℕ} (lo hi : Fin n → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hle : ∀ j, lo j ≤ hi j) :
    let S : Set (Fin n → ℝ) := {p | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1}
    IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) ∧
      (S.Nonempty ↔ (∑ j, lo j ≤ 1 ∧ 1 ≤ ∑ j, hi j)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
