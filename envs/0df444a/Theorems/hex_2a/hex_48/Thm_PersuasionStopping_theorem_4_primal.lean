-- Prove2me | Theorems.hex_2a.hex_48.Thm_PersuasionStopping_theorem_4_primal
-- name    : PersuasionStopping.theorem_4_primal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:31:22.016485+00:00
-- url     : https://prove2.me/theorems/2a486b6a-0449-53a2-8337-78acfd6b21dc
-- title:
--   Theorem 4 (time-risk averse), primal form: the stopping window is bounded by $\bar J^{-1}\circ\underline J(\underline t)$
-- statement:
--   Consider the finite-state persuasion model $(\Theta,\bar T,\mu_0,U,V)$ with $T=[0,\bar T]$, under the standing assumptions and Assumption 2 (continuity): $U$ is continuous on $\Delta(\Theta)\times T$, $V$ is upper semicontinuous, and $\{V(\mu,\cdot)\}_\mu$ is equicontinuous. Suppose $U$ and $V$ are twice differentiable in $t$ on $T$ with
--   $$V''_t(\mu,t)<0\quad\text{and}\quad U''_t(\mu,t)<0\qquad\text{for all }(\mu,t)\in\Delta(\Theta)\times T .$$
--   For $W\in\{U,V\}$ let
--   $$\bar J_W(t)=\sup_{\mu}W'_t(\mu,t),\qquad \underline J_W(t)=\inf_{\mu}W'_t(\mu,t),\qquad \bar J_W^{-1}(y)=\sup\{s\in T:\bar J_W(s)\ge y\}.$$
--
--   Let $f$ solve the relaxed problem (R), and let $\underline t=\inf\{t:(\mu,t)\in\operatorname{supp}f\}$ and $\bar t=\sup\{t:(\mu,t)\in\operatorname{supp}f\}$. Then
--   $$\bar t\le\max\big\{\bar J_V^{-1}\circ\underline J_V(\underline t),\ \bar J_U^{-1}\circ\underline J_U(\underline t)\big\}.$$
--
--   This is the conclusion of Theorem 4 of the source. The source states it for regular $(f,\Lambda)$ solving the Lagrangian problem (D) with $\underline t>0$. Since a primal solution of (D) solves (R), the present form implies it. When both parties are time-risk averse, the window of stopping times is short: its length is controlled by how fast the marginal payoffs in time decline.
--
--   **Formalization Note.** Suprema and infima over beliefs are taken in the extended reals, as in the definitions of $\bar J_W$ and $\underline J_W$ used by the mission statement.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, Theorem 4 (pp. 15-16), proof in Appendix C.4 (p. 39); this is the primal form of the same conclusion

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- Primal form of Theorem 4: under time-risk averse preferences, every solution `f` of (R)
satisfies `t̄ ≤ max{J̄_V⁻¹ ∘ J̲_V(t̲), J̄_U⁻¹ ∘ J̲_U(t̲)}`. -/
theorem theorem_4_primal {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f) :
    Model.supTime f ≤ max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) := by sorry

end PersuasionStopping
