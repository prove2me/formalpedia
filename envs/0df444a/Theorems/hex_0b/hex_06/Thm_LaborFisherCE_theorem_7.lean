-- Prove2me | Theorems.hex_0b.hex_06.Thm_LaborFisherCE_theorem_7
-- name    : LaborFisherCE.theorem_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:53.833356+00:00
-- url     : https://prove2.me/theorems/0b065ba2-78d6-5e05-b0be-c6e159da6b0e
-- title:
--   Theorem 7 (Second welfare theorem) — every nonzero Pareto optimal allocation is a CE after redistributing endowments (corrected: strict quasiconcavity for x ≠ y)
-- statement:
--   Let a labor market with general utilities $u_i$ and disutilities $d_j$ satisfy the standing assumptions and Assumption 2, and let $(\hat x,\hat y)$ be a nonzero Pareto optimal allocation. Then there are budgets $\hat B$ and earning requirements $\hat E$ with $\sum_i\hat B_i=\sum_j\hat E_j=\sum_iB_i$, and prices $\hat p\in\mathbb R^k_+$, such that $(\hat p,\hat x,\hat y)$ is a competitive equilibrium of the market with utilities $u$, disutilities $d$ and endowments $(\hat B,\hat E)$.
--
--   Differences from the source:
--   - generalization: Definitions 3–4 and continuity for functions on ℝ^k (p. 21) → required only on ℝ^k_+ (`orthant k`): StronglyIncreasing, LocallyNonSatiated, ContinuousOn on the orthant, quasi(con)cavity on the orthant; reason: every bundle an agent consumes lies in ℝ^k_+ and the CE and Pareto conditions only evaluate u, d there; a function with the printed property on ℝ^k has it on ℝ^k_+, so the Lean statement specializes to the printed one
--   - correction: strictly quasiconcave: f(λx+(1−λ)y) > min{f(x), f(y)} for any x, y ∈ S, λ ∈ (0,1) (Definition 5, p. 21) → the same inequality for x ≠ y; reason: as printed, x = y forces f(x) > f(x), so no function is strictly quasiconcave and Assumption 2 would be unsatisfiable (the statement vacuous); x ≠ y is the standard definition the proof of Theorem 9 uses (p. 25). Excluded cases: none (only the impossible x = y instance is removed)
--   - encoding: a nonzero allocation (x, y) → (x, y) ≠ (0, 0); reason: same meaning
--   - encoding: a distribution of budgets and incomes (B̂, Ê); p̂ ∈ ℝ^k_+ → real vectors B̂, Ê (not required positive; the proof's B̂_i = ⟨p̂, x̂_i⟩ may be 0) and p̂ with p̂ ≥ 0 inside IsCE; reason: the CE predicate (Definition 2) makes no positivity requirement on endowments
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 7, p. 22

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_ef.hex_0c.Def_LaborFisherCE_Preferences

/-!
# Theorem 7 (Second welfare theorem)

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 7, p. 22 (proof pp. 22–23).

**Formalization Note.**
* General (dis)utilities under Assumption 2 (p. 21; Definitions 3–5 on `ℝ^k_+`, strict
  quasiconcavity for `x ≠ y`).
* The redistributed endowments `(B̂, Ê)` are arbitrary reals with
  `Σ_i B̂_i = Σ_j Ê_j = Σ_i B_i`; they may be `0` for some agents (the proof sets
  `B̂_i = ⟨p̂, x̂_i⟩`), so the competitive-equilibrium predicate `IsCE` used for `(p̂, x̂, ŷ)` with
  endowments `(B̂, Ê)` makes no positivity requirement. `p̂ ∈ ℝ^k_+` (zero coordinates allowed,
  as printed) is part of `IsCE`.
* Hypotheses also include the standing assumptions on the original endowments (pp. 8–9).
-/

namespace LaborFisherCE

open Finset

/-- **Theorem 7 (Second welfare theorem)** (arXiv:2606.15060v1, p. 22): under Assumption 2,
for every nonzero Pareto optimal allocation `(x̂, ŷ)` there are budgets `B̂` and earning
requirements `Ê` with `Σ_i B̂_i = Σ_j Ê_j = Σ_i B_i` and prices `p̂ ∈ ℝ^k_+` such that
`(p̂, x̂, ŷ)` is a competitive equilibrium for the endowments `(B̂, Ê)`. -/
theorem theorem_7 {n m k : ℕ} (M : Market n m k) (hM : M.Standing) (hA2 : M.Assumption2)
    (xh : Fin n → Fin k → ℝ) (yh : Fin m → Fin k → ℝ) (hPO : M.IsParetoOptimal xh yh)
    (hne : (xh, yh) ≠ (0, 0)) :
    ∃ (Bh : Fin n → ℝ) (Eh : Fin m → ℝ) (ph : Fin k → ℝ),
      ∑ i, Bh i = ∑ i, M.B i ∧ ∑ j, Eh j = ∑ i, M.B i ∧
        IsCE M.u M.d Bh Eh ph xh yh := by sorry

end LaborFisherCE
