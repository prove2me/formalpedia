-- Prove2me | Theorems.hex_31.hex_25.Thm_BudgetWelfare_proposition_5_lower_bound_n
-- name    : BudgetWelfare.proposition_5_lower_bound_n
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:14.137486+00:00
-- url     : https://prove2.me/theorems/3125b8f1-c4e1-5d9d-8a5e-98c849616eac
-- title:
--   Proposition 5 — every single-minded proportional mechanism loses $\alpha^\star(n)$ on some profile
-- statement:
--   **Proposition 5.** For every $n \ge 1$ and every single-minded proportional budget aggregation mechanism $A$, there exist $m \ge 2$ and a profile $P \in \mathcal P_{n,m}$ with $w_{Opt}/w(A(P)) \ge \alpha^\star(n)$, i.e. some allocation $b \in \Delta(m-1)$ has $w(b) \ge \alpha^\star(n)\, w(A(P))$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 5, p. 11 (PDF p. 12)

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional

namespace BudgetWelfare

/-- **Proposition 5** (arXiv:2602.23027v2, p. 11, PDF p. 12): for every `n ∈ ℕ` and every
single-minded proportional budget aggregation mechanism `A`, there exist `m ≥ 2` and a profile
`P ∈ 𝒫_{n,m}` with `w_Opt / w(A(P)) ≥ α⋆(n)`, written cross-multiplied: some `b ∈ Δ(m−1)` has
`w(b) ≥ α⋆(n) · w(A(P))`. -/
theorem proposition_5_lower_bound_n (n : ℕ) (hn : 1 ≤ n) (A : Mechanism) (hA : IsMechanism A)
    (hsm : SMProportional A) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ P : Profile n m, ∃ b ∈ stdSimplex ℝ (Fin m),
      alphaStar n * welfare P (A P) ≤ welfare P b := by sorry

end BudgetWelfare
