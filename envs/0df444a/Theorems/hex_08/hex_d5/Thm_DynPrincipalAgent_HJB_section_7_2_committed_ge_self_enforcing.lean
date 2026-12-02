-- Prove2me | Theorems.hex_08.hex_d5.Thm_DynPrincipalAgent_HJB_section_7_2_committed_ge_self_enforcing
-- name    : DynPrincipalAgent.HJB.section_7_2_committed_ge_self_enforcing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:43:35.540932+00:00
-- url     : https://prove2.me/theorems/08d5f233-bebd-5574-ad7c-afc8a519d32b
-- title:
--   Section 7.2: $V^P_0(\theta;t)\le V^{S,P}_0(\theta;t)=u^S_0(\theta;t,R^\theta_t)$
-- statement:
--   Let Assumptions 2.2 and 2.7 hold, fix a type $\theta$ and $0\le t<T$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let $V^P_0(\theta;t)$ be the principal's value over self-enforcing contracts (2.25), and let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the committed value (7.1). Then
--   $$
--   V^P_0(\theta;t)\ \le\ u^S_0\big(\theta;t,R^\theta_t\big)=V^{S,P}_0(\theta;t).
--   $$
--
--   This is the first comparison of Section 7.2: forcing the contract to be self-enforcing (the agent's continuation utility must stay above $R^\theta$) can only lower the principal's value relative to committed contracts with the participation constraint at time $t$ only. A self-enforcing contract promising $x=Y^{\theta,\eta}_t\in[R^\theta_t,\overline L^\theta_t]$ is a committed contract at $x$, so its reward is at most $u^S_0(\theta;t,x)\le u^S_0(\theta;t,R^\theta_t)$ by the monotonicity in Theorem 7.1 (i).
--
--   **Formalization Note** $u^S_0(\theta;t,R^\theta_t)$ is written out as the supremum (`sSup`) of the set of rewards of committed contracts at $x=R^\theta_t$, each with a version $I$ of the Itô integral defining $\mathbb P^{\theta,Z}$. The measurability hypothesis guarantees that the self-enforcing value set is nonempty (by (2.24)) and that $u^S_0$ is monotone; it makes the zero-sensitivity effort progressively measurable including $s>T$ where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 7.2, p. 35: "First, recall (2.24), it is obvious that V^{S,P}_0(θ; t) ≥ V^P_0(θ; t)", with V^{S,P}_0(θ; t) = u^S_0(θ; t, R^θ_t) by Theorem 7.1 (i), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem section_7_2_committed_ge_self_enforcing {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h27 : M.A27) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) :
    M.V0P S θ t ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by sorry
end DynPrincipalAgent.HJB
