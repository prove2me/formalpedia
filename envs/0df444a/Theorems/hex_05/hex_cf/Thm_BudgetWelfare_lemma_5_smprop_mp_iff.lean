-- Prove2me | Theorems.hex_05.hex_cf.Thm_BudgetWelfare_lemma_5_smprop_mp_iff
-- name    : BudgetWelfare.lemma_5_smprop_mp_iff
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:13.569094+00:00
-- url     : https://prove2.me/theorems/05cff361-b418-508c-a255-1a436c50e584
-- title:
--   Lemma 5 — a moving-phantom mechanism is single-minded proportional iff it has a representation with $f_k(1) = (n-k)/n$
-- statement:
--   **Lemma 5.** A moving-phantom mechanism $A$ is single-minded proportional if and only if there is a family of phantom systems $F_n = \{f_k \mid k \in [n]_0\}$, $n \in \mathbb N$, that produces the same outcome as $A$ for every instance, with $f_k(1) = \frac{n-k}{n}$ for all $n \in \mathbb N$ and $k \in [n]_0$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: "produces the same outcome as A for every instance"; "moving-phantom mechanism" → InducedBy A F: on every profile A(P) is the median vector of F_n at a time of normalization; IsMovingPhantomMech A; reason: equivalent, the output of A^F being the (unique, by the cited result of Freeman et al.) normalization-time output
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Lemma 5, p. 19 (PDF p. 20); proof Appendix A.4, pp. 31–32 (PDF pp. 32–33)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional

namespace BudgetWelfare

/-- **Lemma 5** (arXiv:2602.23027v2, p. 19, PDF p. 20; proof Appendix A.4, pp. 31–32): a
moving-phantom mechanism `A` is single-minded proportional if and only if there is a family of
phantom systems `F_n = {f_k | k ∈ [n]_0}`, `n ∈ ℕ`, that produces the same outcome as `A` for
every instance, with `f_k(1) = (n − k)/n` for all `n ∈ ℕ` and `k ∈ [n]_0`. -/
theorem lemma_5_smprop_mp_iff (A : Mechanism) (hmp : IsMovingPhantomMech A) :
    SMProportional A ↔
      ∃ F : ℕ → ℕ → ℝ → ℝ, IsPhantomFamily F ∧
        (∀ n : ℕ, 1 ≤ n → ∀ k ≤ n, F n k 1 = ((n : ℝ) - k) / n) ∧ InducedBy A F := by sorry

end BudgetWelfare
