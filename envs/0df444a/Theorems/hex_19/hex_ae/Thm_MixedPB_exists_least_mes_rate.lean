-- Prove2me | Theorems.hex_19.hex_ae.Thm_MixedPB_exists_least_mes_rate
-- name    : MixedPB.exists_least_mes_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:43:18.517099+00:00
-- url     : https://prove2.me/theorems/19aeed5f-3611-5fee-8544-16cff2800e84
-- title:
--   Existence of the least MES rate for an affordable project
-- statement:
--   **Existence of the least MES rate.**
--
--   Consider a state of the Method of Equal Shares in which every voter $i$ has a nonnegative remaining budget $r_i$. Let $p$ be a project with satisfaction weight $\mu(p)>0$ whose supporters can jointly afford it:
--   $$c(p)\le\sum_{i\in N_p}r_i .$$
--   Then the set of rates $\rho\ge0$ satisfying
--   $$\sum_{i\in N_p}\min\{r_i,\ \rho\,\mu(p)\}=c(p)$$
--   is nonempty and has a least element. This least element is the price $\rho$ at which MES would buy $p$ from this state.
--
--   This guarantees that the MES selection step is well defined: every affordable project has a least rate, so MES can compare these rates and select a project.
--
--   **Formalization Note** `IsLeastMESRate I μ s p ρ` states that $\rho$ is an MES rate for $p$ in state $s$ and is at most every other such rate; `SupporterFunds I s p` is $\sum_{i\in N_p}r_i$.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares: the minimal rho with sum of min(b_i, rho mu(p)) = c(p))

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- Every MES-affordable project has a least MES rate: if the supporters' remaining budgets
are nonnegative and together cover `c(p)`, the set of rates `ρ ≥ 0` with
`∑ min(r_i, ρ μ(p)) = c(p)` has a least element. -/
theorem exists_least_mes_rate {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (hr : ∀ i, 0 ≤ s.remaining i) (hμ : 0 < μ p)
    (hf : I.cost p ≤ SupporterFunds I s p) :
    ∃ ρ, IsLeastMESRate I μ s p ρ := by sorry

end MixedPB
