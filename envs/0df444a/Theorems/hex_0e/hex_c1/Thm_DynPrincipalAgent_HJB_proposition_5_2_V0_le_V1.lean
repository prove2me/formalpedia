-- Prove2me | Theorems.hex_0e.hex_c1.Thm_DynPrincipalAgent_HJB_proposition_5_2_V0_le_V1
-- name    : DynPrincipalAgent.HJB.proposition_5_2_V0_le_V1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:27:33.897158+00:00
-- url     : https://prove2.me/theorems/0ec19b18-510f-5cf8-ae70-5b15e5adbeee
-- title:
--   Proposition 5.2 (proof): $V^P_0(\theta;t)\le\sup_{R^\theta_t\le x\le\overline L^\theta_t}u_1(\theta;t,x)$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), fix a type $\theta$ and $t\in[0,T)$. Then:
--
--   1. For every self-enforcing reward $J_P(\theta;t,\eta)$ there is $x\in[R^\theta_t,\overline L^\theta_t]$ with
--   $$J_P(\theta;t,\eta)\le u_1(\theta;t,x).$$
--   2. The values $\{u_1(\theta;t,x):R^\theta_t\le x\le\overline L^\theta_t\}$ are bounded above.
--   3. If self-enforcing contracts exist on $[t,T]$, then
--   $$V^P_0(\theta;t)\ \le\ \sup_{R^\theta_t\le x\le\overline L^\theta_t}u_1(\theta;t,x).$$
--
--   By Proposition 3.8, (3.10), the right-hand side of item 3 is $V^P_1(\theta;t)$, the principal's value when the agent may quit once. Item 3 is therefore the inequality $V^P_1(\theta;t)\ge V^P_0(\theta;t)$ in the proof of Proposition 5.2, the base case of the monotonicity of $u_n$ and $V^P_n$ in $n$. A self-enforcing contract started at $x=Y^{\theta,\eta}_t\ge R^\theta_t$ is never quit, so it is also admissible for $u_1(\theta;t,x)$ with the same reward. Every admissible starting point lies below $\overline L^\theta_t$ by (2.18).
--
--   **Formalization Note** The self-enforcing rewards are `valSet0`, $V^P_0$ is `Model.V0P` (their supremum) and $u_1$ is `Model.u1`. The hypothesis in item 3 is the nonemptiness of `valSet0`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 5.2, p. 28 ("V^A_1(θ; t, η) ≥ Y^{θ;η}_t ≥ R^θ_t ... τ^{θ;t,η} = T. Then by (2.25) and (3.8) we see that V^P_1(θ; t) ≥ J_P(θ; t, η), and thus V^P_1(θ; t) ≥ V^P_0(θ; t)"); V^P_1 via Proposition 3.8, (3.10), p. 15; (2.18), p. 10.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_5_2_V0_le_V1 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ)
    (ht0 : 0 ≤ t) (htT : t < M.T) :
    (∀ v ∈ M.valSet0 S θ t.toNNReal, ∃ x ∈ Icc (M.R θ t) (M.Lbar θ t), v ≤ M.u1 S θ t x) ∧
    BddAbove (M.u1 S θ t '' Icc (M.R θ t) (M.Lbar θ t)) ∧
    ((M.valSet0 S θ t.toNNReal).Nonempty →
      M.V0P S θ t ≤ sSup (M.u1 S θ t '' Icc (M.R θ t) (M.Lbar θ t))) := by sorry
end DynPrincipalAgent.HJB
