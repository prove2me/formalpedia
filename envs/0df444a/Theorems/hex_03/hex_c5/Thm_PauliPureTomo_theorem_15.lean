-- Prove2me | Theorems.hex_03.hex_c5.Thm_PauliPureTomo_theorem_15
-- name    : PauliPureTomo.theorem_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:56.98995+00:00
-- url     : https://prove2.me/theorems/03c5e7a8-9eb8-5777-a9b0-64c5a190a35d
-- title:
--   Theorem 15 (corrected: $\tilde O(1/\alpha^2)$ queries) — classical Rademacher norm estimation
-- statement:
--   There are absolute constants $C>0$ and $k$ such that for every $\alpha\in(0,1)$ and $N\ge1$ there is a (possibly randomized) nonadaptive choice of queries $k_1,\dots,k_M\in[N]$ (repetitions allowed), always with
--   $$M\le C\alpha^{-2}(1+\log(1/\alpha))^k=\tilde O(1/\alpha^2),$$
--   and an estimator such that, for every unknown $v\in[-1,1]^N$, if query $k_j$ is answered by an independent Rademacher variable $X_j\in\{\pm1\}$ with $\mathbb E[X_j]=v_{k_j}$, the estimate $\hat q$ satisfies
--   $$\Big|\hat q-\sqrt{\mathbb E_{k\leftarrow[N]}[v_k^2]}\Big|\le\alpha$$
--   with probability at least $2/3$.
--
--   Differences from the source:
--   - correction: $M=O(1/\alpha^2)$ queries → $M\le C\alpha^{-2}(1+\log(1/\alpha))^k=\tilde O(1/\alpha^2)$; reason: evidence: Algorithms 3–4 make $\sum_jT_jm_j=(J+1)\alpha^{-2}m_0=\Theta(\alpha^{-2}\log^2(1/\alpha))$ queries, the proof ends by “reducing $\alpha$ by a logarithmic factor” (p. 23), and the overview (p. 4) says “$T$ to be $\tilde O(1/\alpha^2)$”. The printed $O(1/\alpha^2)$ is not refuted, only unproved; it is kept in the inventory as a moderator question
--   - encoding: a (possibly randomized) nonadaptive scheme and an estimate → a probability law (PMF) on (query list, seed) chosen before any measurement, and an estimator of the queries, the seed and the $\pm1$ outcomes; reason: the seed carries the internal randomness (e.g. the coin choosing $X$ or $-Y$, p. 15); outcomes are independent given the queries
--   - encoding: $v\in[-1,1]^N$ → $N\ge1$; reason: $\mathbb E_{k\leftarrow[N]}$ needs $[N]\neq\emptyset$
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Theorem 15, p. 14 (proof pp. 18–23)

import Mathlib
import Definitions.hex_44.hex_3b.Def_PauliPureTomo_rademacherSuccess

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo

/-- Theorem 15 (classical Rademacher norm estimation), arXiv:2601.04444v2, p. 14, corrected to
`M = Õ(1/α²)` queries (`≤ C α^{-2} (1 + log(1/α))^k`): a nonadaptive (possibly randomized)
query scheme and an estimator `q̂` with `|q̂ − √(E_{k∼[N]} v_k²)| ≤ α` with probability `≥ 2/3`,
for every `v ∈ [−1,1]^N`. -/
theorem theorem_15 :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, 1 ≤ N →
      ∃ (law : PMF (List (Fin N) × ℕ)) (est : List (Fin N) → ℕ → List Bool → ℝ),
        (∀ q ∈ law.support, (q.1.length : ℝ) ≤ C * (1 / α ^ 2) * (1 + Real.log (1 / α)) ^ k) ∧
        ∀ v : Fin N → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
          (2 / 3 : ℝ≥0∞) ≤ rademacherSuccess law est v
            (fun q => |q - Real.sqrt ((∑ i, v i ^ 2) / N)| ≤ α) := by sorry

end PauliPureTomo
