-- Prove2me | Theorems.hex_32.hex_fa.Thm_DynPrincipalAgent_HJB_remark_7_3_u0_le_uS0
-- name    : DynPrincipalAgent.HJB.remark_7_3_u0_le_uS0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:04:39.841304+00:00
-- url     : https://prove2.me/theorems/32fa05e4-b482-5232-9936-5c82a59883f7
-- title:
--   Remark 7.3: $\underline u_0\le u^S_0$ — self-enforcing value below committed value
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, $0\le t<T$ and $x\le\overline L^\theta_t$. Let
--   $$
--   \overline{\mathcal A}^\theta_{t,x}:=\big\{(\eta,Z)\in\mathcal A^\theta_{t,x}:\ \mathcal X^{\theta;t,x,\eta,Z}_s\ge R^\theta_s,\ s\in[t,T],\ \text{a.s.}\big\}
--   $$
--   be the set of committed contracts whose forward utility (2.14) never falls below the individual reservation $R^\theta$, and let
--   $$
--   \underline u_0(\theta;t,x):=\sup_{(\eta,Z)\in\overline{\mathcal A}^\theta_{t,x}}J_P(\theta;t,\eta),\qquad
--   u^S_0(\theta;t,x):=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}J_P(\theta;t,\eta),
--   $$
--   where $J_P(\theta;t,\eta)=\mathbb E^{\mathbb P^{\theta,Z}}\big[\int_t^T(I^h(\theta;s,Z_s)-\eta_s)\,ds\big]$ is the principal's reward. The first is the value function (7.8) characterising the self-enforcing problem, the second is the committed value (7.1). If $\overline{\mathcal A}^\theta_{t,x}\neq\emptyset$, then
--   $$
--   \underline u_0(\theta;t,x)\ \le\ u^S_0(\theta;t,x).
--   $$
--
--   This is the first claim of Remark 7.3. A self-enforcing contract is in particular a committed contract, and the committed value is finite. It is the reason the principal's self-enforcing value never exceeds her committed value.
--
--   **Formalization Note** Both values are written as `sSup` over the rewards of admissible pairs together with a version $I$ of the Itô integral $\int I^h(\theta;s,Z_s)\,dB_s$ defining $\mathbb P^{\theta,Z}$. For $\underline u_0$ the continuous version $J$ of $\int Z\,dB$ is recorded explicitly, because the constraint $\mathcal X\ge R^\theta$ is stated pathwise. Nonemptiness of $\overline{\mathcal A}^\theta_{t,x}$, i.e. $x\ge\overline R^\theta_t$ in the paper's notation, is assumed: the supremum of the empty set is $0$ in Lean.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 7.3, p. 35, (7.8): "Then one can easily show that u0 ≤ u^S_0"; u^S_0 from (7.1), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_7_3_u0_le_uS0 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0)
    (ht : t < M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t)
    (hne : {v : ℝ | ∃ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J ∧
        (∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → M.R θ s ≤ M.fwd θ t x η Z J s ω) ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}.Nonempty) :
    sSup {v : ℝ | ∃ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J ∧
        (∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → M.R θ s ≤ M.fwd θ t x η Z J s ω) ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by sorry
end DynPrincipalAgent.HJB
