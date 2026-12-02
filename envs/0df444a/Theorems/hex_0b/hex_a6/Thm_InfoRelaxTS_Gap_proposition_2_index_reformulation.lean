-- Prove2me | Theorems.hex_0b.hex_a6.Thm_InfoRelaxTS_Gap_proposition_2_index_reformulation
-- name    : InfoRelaxTS.Gap.proposition_2_index_reformulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:56:04.68016+00:00
-- url     : https://prove2.me/theorems/0ba69103-b648-568d-aa31-4d37d224f216
-- title:
--   Proposition 2: closed form of the IRS.Index single-arm inner problem
-- statement:
--   This is Proposition 2 of Min, Maglaras and Moallemi: the closed-form reformulation (49)/(74) of the single-armed inner problem (46) used by the IRS.Index policy.
--
--   **Setting.** A single stochastic arm competes with an outside option of known reward $\lambda$ over $T$ periods. Fix an outcome. Then $\hat\mu_{i}$ $(i\ge0)$ is the posterior predictive mean after $i$ observations of the stochastic arm, and $\Gamma_i=\mathbb E_{y_{i}}[\max(\mu(\theta),\lambda)]$, both real sequences. An action sequence is encoded by its set $S\subseteq\{0,\dots,T-1\}$ of (0-based) pull times. Let $n_t=|\{s\in S:s<t\}|$ be the number of pulls before period $t$. The inner objective (46) is
--
--   $$
--   J(S)=\sum_{t=0}^{T-1}\Big(\hat\mu_{n_t}\mathbf 1\{t\in S\}+\lambda\,\mathbf 1\{t\notin S\}-(T-t-1)\big(\Gamma_{n_{t+1}}-\Gamma_{n_t}\big)\Big).
--   $$
--
--   **Claim.** For arbitrary real sequences $\hat\mu,\Gamma$ and real $\lambda$,
--
--   $$
--   \max_{S\subseteq\{0,\dots,T-1\}}J(S)=\max_{0\le n\le T}\Big\{T\,\Gamma_0+(T-n)\big(\lambda-\min_{0\le i\le n}\Gamma_i\big)+\sum_{i=1}^{n}\big(\hat\mu_{i-1}-\Gamma_{i-1}\big)\Big\}.
--   $$
--
--   The decision variable $n$ is the total number of pulls of the stochastic arm. This reformulation lets the IRS.Index policy solve each single-arm subproblem in $O(T)$ operations.
--
--   **Formalization Note** The identity is purely deterministic. Periods are 0-based (the paper's period $t$ is index $t-1$), and $\min$ is `Finset.inf'`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, §3.5 eqs. (46)-(49) and Appendix B.3, Proposition 2, eqs. (74)-(82)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_2_index_reformulation (T : ℕ) (μh Γ : ℕ → ℝ) (lam : ℝ) :
    ((Finset.range T).powerset).sup' ⟨∅, Finset.empty_mem_powerset _⟩ (fun S =>
      ∑ t ∈ Finset.range T,
        ((if t ∈ S then μh ((S.filter (· < t)).card) else lam) -
          ((T : ℝ) - (t + 1)) * (Γ ((S.filter (· < t + 1)).card) - Γ ((S.filter (· < t)).card)))) =
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun m =>
      T * Γ 0 + ((T : ℝ) - m) * (lam - (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one Γ) +
        ∑ i ∈ Finset.range m, (μh i - Γ i)) := by sorry

end InfoRelaxTS.Gap
