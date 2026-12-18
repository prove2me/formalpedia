-- Prove2me | Theorems.hex_1c.hex_92.Thm_MixedPB_exists_mes_outcome
-- name    : MixedPB.exists_mes_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:57:23.167016+00:00
-- url     : https://prove2.me/theorems/1c923e00-7901-5e7a-a425-7998d7ab34f2
-- title:
--   MES is well defined: an MES outcome always exists
-- statement:
--   **The Method of Equal Shares always produces an outcome.**
--
--   Let $\mu$ be a satisfaction function with $\mu(q)>0$ for every project, let $P_0$ be a set of pre-selected projects, and let $b_1,\dots,b_n\ge0$ be initial voter budgets. Then MES started from $P_0$ with budgets $b$ has a terminal run. That is, there is an outcome $P^*\supseteq P_0$ obtained by repeatedly buying an affordable project at the least price $\rho$ (among all affordable projects' least rates), until no remaining project is affordable.
--
--   The mixed rules of the paper run MES after a pre-allocation step. This result shows that the MES stage is always well defined, for every pre-selected set and every nonnegative voter-budget profile. Every guarantee stated "for every MES outcome" is therefore non-vacuous.
--
--   **Formalization Note** `IsMESOutcome I μ P₀ b P*` asks for a run of `MESRun` (each step selects a purchasable project with a least rate that is minimal among all purchasable projects) ending in a state where no unchosen project is affordable.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares) and Section 3 (mixed voting rules)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open scoped BigOperators

namespace MixedPB

/-- MES is well defined: with positive satisfaction weights and nonnegative initial budgets,
some terminal MES run starts from `P₀`, so an MES outcome exists. -/
theorem exists_mes_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ Pstar, IsMESOutcome I μ P₀ b Pstar := by sorry

end MixedPB
