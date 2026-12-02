-- Prove2me | Theorems.hex_29.hex_9e.Thm_DynPrincipalAgent_HJB_prop_2_8_rate
-- name    : DynPrincipalAgent.HJB.prop_2_8_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:27:45.689912+00:00
-- url     : https://prove2.me/theorems/299e9d42-966c-538f-870b-97654621c13f
-- title:
--   Prop. 2.8: $\sqrt{\delta'}+\delta'+C_0\delta\le C\sqrt{\rho(\delta)}$, $\delta'=\rho(\delta)+\Lambda_0\delta$
-- statement:
--   Let Assumption 2.2 hold and put $\delta'=\rho(\delta)+\Lambda_0\delta$. There is a constant $C>0$ (depending on $\Lambda_0$, $C_0$ and $\rho(T)$) such that
--   $$\sqrt{\delta'}+\delta'+C_0\,\delta\le C\sqrt{\rho(\delta)}\qquad\text{for all }0\le\delta\le T .$$
--
--   This is the final step of both cases in the proof of Proposition 2.8, which converts the bounds $C[\sqrt{\delta'}+\delta']+C_0\delta$ into the rate $C\sqrt{\rho(\delta)}$ of (2.26). It uses the normalization $\delta\le\rho(\delta)$ and the monotonicity of the modulus $\rho$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Proposition 2.8, Step 2, p. 40 (Cases 1 and 2: "C[√δ′ + δ′] + V^P_0(θ; 0) + C0δ ≤ V^P_0(θ; 0) + C√ρ(δ)" with δ′ := ρ(δ) + Λ0δ).

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem prop_2_8_rate {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ M.T →
      Real.sqrt (M.ρ δ + M.Λ₀ * δ) + (M.ρ δ + M.Λ₀ * δ) + M.C₀ * δ ≤ C * Real.sqrt (M.ρ δ) := by sorry
end DynPrincipalAgent.HJB
