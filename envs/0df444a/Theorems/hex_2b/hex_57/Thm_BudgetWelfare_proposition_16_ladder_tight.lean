-- Prove2me | Theorems.hex_2b.hex_57.Thm_BudgetWelfare_proposition_16_ladder_tight
-- name    : BudgetWelfare.proposition_16_ladder_tight
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:44.317513+00:00
-- url     : https://prove2.me/theorems/2b57a0d8-84c7-5092-a7e7-137cb05f316a
-- title:
--   Proposition 16 — the Ladder bound is attained as a supremum ($n \ge 3$)
-- statement:
--   **Proposition 16.** For every $n \ge 3$ there is a sequence of profiles $(P^{(r)})_{r \in \mathbb N}$ with $n$ voters such that the Ladder outcomes $a_r$ and the optimal outcomes $a^{Opt}_r$ satisfy $\sup_{r} \frac{w(a^{Opt}_r)}{w(a_r)} = \max_{\ell \in [n]} \frac{n\ell}{n + (\ell-1)^2} =: M$. Written cross-multiplied: for every $r$ and $b \in \Delta(m_r - 1)$, $w(b) \le M\, w(a_r)$, and for every $\varepsilon > 0$ some $r$ and $b$ have $w(b) \ge (M - \varepsilon)\, w(a_r)$.
--
--   Differences from the source:
--   - encoding: sup_r w(a^Opt_r)/w(a_r) = M → every ratio ≤ M (cross-multiplied) and for every ε > 0 some ratio ≥ M − ε (cross-multiplied); reason: the characterization of the supremum; with w_Opt > 0 the first clause forces w(a_r) > 0, so the cross-multiplied form is the ratio form
--   - encoding: sequence indexed by r ∈ ℕ = {1, 2, …} → indexed by Lean's ℕ (from 0), with the number of alternatives m_r ≥ 2 chosen per term; reason: an index shift; the statement is existential in the sequence
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 16, p. 46 (PDF p. 47)

import Mathlib
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Proposition 16** (arXiv:2602.23027v2, p. 46, PDF p. 47): for every `n ≥ 3` there is a
sequence of profiles `(P^{(r)})_{r ∈ ℕ}` with `n` voters such that the Ladder outcomes `a_r` and
the optimal outcomes `a^Opt_r` satisfy
`sup_{r ∈ ℕ} w(a^Opt_r)/w(a_r) = max_{ℓ ∈ [n]} nℓ/(n + (ℓ − 1)²)`.

The supremum is written cross-multiplied: every ratio is at most the bound (`w(b) ≤ bound · w(a_r)`
for every `b ∈ Δ(m_r − 1)`), and for every `ε > 0` some ratio is at least `bound − ε`. -/
theorem proposition_16_ladder_tight (n : ℕ) (hn : 3 ≤ n) :
    ∃ (m : ℕ → ℕ) (P : (r : ℕ) → Profile n (m r)), (∀ r, 2 ≤ m r) ∧
      (∀ r, ∀ b ∈ stdSimplex ℝ (Fin (m r)),
        welfare (P r) b ≤ ladderBound n * welfare (P r) (ladder (P r))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r, ∃ b ∈ stdSimplex ℝ (Fin (m r)),
        (ladderBound n - ε) * welfare (P r) (ladder (P r)) ≤ welfare (P r) b) := by sorry

end BudgetWelfare
