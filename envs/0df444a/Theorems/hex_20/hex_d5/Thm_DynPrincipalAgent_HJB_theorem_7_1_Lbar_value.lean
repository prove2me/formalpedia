-- Prove2me | Theorems.hex_20.hex_d5.Thm_DynPrincipalAgent_HJB_theorem_7_1_Lbar_value
-- name    : DynPrincipalAgent.HJB.theorem_7_1_Lbar_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:37:40.865297+00:00
-- url     : https://prove2.me/theorems/20d5d4b1-73da-5c95-a6ea-76e34544f2af
-- title:
--   Thm. 7.1 (iii): $J^P(\theta;t,\eta)=-C_0(T-t)$ at $x=\overline L^\theta_t$
-- statement:
--   Let Assumption 2.2 hold, let $\theta$ be a type and $t\in[0,T)$. For every admissible contract $(\eta,Z)\in\mathcal A^\theta_{t,\overline L^\theta_t}$ starting at the upper barrier $\overline L^\theta_t=\int_t^Tf(\theta;s,C_0)\,ds$, the principal's reward in the standard problem (2.22) is
--   $$J^P(\theta;t,\eta)=\mathbb E^{\theta,Z}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)ds\Big]=-C_0\,(T-t).$$
--
--   Consequently the standard dynamic value function (7.1) satisfies $u^S_0(\theta;t,\overline L^\theta_t)=-C_0(T-t)$ whenever $\mathcal A^\theta_{t,\overline L^\theta_t}\neq\emptyset$. This is the first boundary condition in (7.4) of Theorem 7.1 (iii). The reason is that at the upper barrier the only admissible contract is $\eta\equiv C_0$, $Z\equiv0$ (`admissible_at_Lbar`). Under it the agent exerts no effort, and $\mathbb P^{\theta,Z}=\mathbb P$.
--
--   **Formalization Note** $\mathbb E^{\theta,Z}$ is the integral under `M.girsanov`, with the Itô integral $I$ of the agent's optimal effort supplied as a hypothesis, as in `lemma_2_5`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), boundary condition u^S_0(θ; t, L̄^θ_t) = −C0(T − t) in (7.4), p. 34; u^S_0 from (7.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_Lbar_value {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (ht : t < M.T) (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t (M.Lbar θ t) η Z)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I) :
    ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) = -M.C₀ * ((M.T : ℝ) - t) := by sorry
end DynPrincipalAgent.HJB
