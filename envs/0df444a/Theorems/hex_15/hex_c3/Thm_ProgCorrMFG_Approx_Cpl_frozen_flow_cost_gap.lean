-- Prove2me | Theorems.hex_15.hex_c3.Thm_ProgCorrMFG_Approx_Cpl_frozen_flow_cost_gap
-- name    : ProgCorrMFG.Approx.Cpl.frozen_flow_cost_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:01:41.872414+00:00
-- url     : https://prove2.me/theorems/15c39c13-8427-5d51-91c0-1acb954bbb98
-- title:
--   A deviating player's cost is asymptotically its cost against the frozen consistent flow
-- statement:
--   Let $\mathcal X$ and $\Gamma$ be finite, let the model $(\Psi, f, F)$ satisfy (A2) and (A3), and let $\mathfrak m_0$ be the initial law. Fix a flow $m = (m_t)_{t=0}^T$, a probability measure $\lambda$ on a seed space $S$ and a measurable map $A : S \to \mathcal R$ (player $j$'s suggestion is $A(s_j)$, the seeds $s_j$ i.i.d. $\sim \lambda$), and assume that $m$ is **consistent**: for all $t$ and $y \in \mathcal X$,
--   $$\sum_{\varphi \in \mathcal R} \lambda(A^{-1}\{\varphi\})\, \pi^\varphi_t(y) = m_t(y),$$
--   where $\pi^\varphi_t$ is the law at time $t$ of a single player using $\varphi$ against the flow $m$.
--
--   For $N = n+2$ players, let player $0$ deviate by an arbitrary measurable rule $g^n_t(\vartheta_t, s_0) \in \hat{\mathcal E}_{t,N}$ (a progressive feedback depending on its own path and on the empirical measures of the others), while every other player follows its suggestion. Let $J^{\mathrm{act}}_n$ be player $0$'s realized cost in the $N$-player game (driven by the empirical measures $\mu^{0,N}_t$) and $J^{\mathrm{hat}}_n$ its realized cost when its own state and costs are driven by the frozen flow $m$ instead (all players using the same noises). Then
--   $$\lim_{n\to\infty} \mathbb E\,\bigl|J^{\mathrm{act}}_n - J^{\mathrm{hat}}_n\bigr| = 0,$$
--   uniformly over the choice of deviations in the sense that no assumption on $(g^n)_n$ beyond measurability is made.
--
--   This is the propagation-of-chaos step behind (6.2) and (6.3) of Theorem 6.2: a single deviating player cannot influence the empirical measure of the others, which by a law of large numbers stays close to the consistent flow $m$, so its cost is asymptotically that of a player facing the mean field $m$.
--
--   **Formalization Note** The processes and costs are `xact`, `xhat`, `costAct`, `costHat` from the definition `ProgCorrMFG_Approx_FrozenFlow`, on the canonical space with law `PTh m₀ λ N`; (A2) is used only through its first part (the modulus $\omega$).
-- source:
--   Campi, Cannerozzi, Fischer (2022), arXiv:2212.01656v1, §6, proof of Theorem 6.2, pp. 18–24 (convergence of (6.16)–(6.17), step (6.18)–(6.19) and Claim 6.4), reorganized as a coupling with a frozen flow

import Mathlib
import Definitions.hex_76.hex_19.Def_ProgCorrMFG_Approx_Model
import Definitions.hex_5a.hex_7d.Def_ProgCorrMFG_Approx_NPlayer
import Definitions.hex_54.hex_11.Def_ProgCorrMFG_Approx_FrozenFlow

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

namespace ProgCorrMFG.Approx.Cpl

theorem frozen_flow_cost_gap {T : ℕ} {X G S : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [MeasurableSpace S]
    (M : Model T X G) (hΨ : M.PsiMeasurable) (hA2 : M.A2) (hA3 : M.A3)
    (m₀ : Measure X) [IsProbabilityMeasure m₀] (lam : Measure S) [IsProbabilityMeasure lam]
    (m : Flow T X) (A : S → Strat T X G) (hA : Measurable A) (hcons : Consistent M m₀ lam m A)
    (g : ∀ n : ℕ, Dev T X G S (n + 2))
    (hg : ∀ n t, Measurable (fun q : I × S => g n t q.1 q.2)) :
    Tendsto (fun n => ∫ θ, |costAct M A (g n) θ - costHat M m A (g n) θ| ∂(PTh m₀ lam (n + 2)))
      atTop (𝓝 0) := by sorry

end ProgCorrMFG.Approx.Cpl
