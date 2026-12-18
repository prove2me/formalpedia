-- Prove2me | Theorems.hex_19.hex_74.Thm_RiskBasedADL_adl_trajectory_lipschitz
-- name    : RiskBasedADL.adl_trajectory_lipschitz
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:29.067804+00:00
-- url     : https://prove2.me/theorems/197484b3-5d5e-577b-8400-814ec9f383eb
-- title:
--   Lemma A.12 — ADL trajectories are nondecreasing, 1-Lipschitz, absolutely continuous; derivatives sum to 1 a.e.
-- statement:
--   Let a mechanism satisfy Assumptions A.9 and A.10, and fix $s\in S$. For each $i$, the map $Q\mapsto x_i(s,Q)$ is nonnegative, nondecreasing and 1-Lipschitz on $[0,\sum_iq_i]$, hence absolutely continuous there. For Lebesgue-a.e. $Q\in[0,\sum_iq_i]$:
--   - every trajectory is differentiable at $Q$;
--   - $0\le\partial_Qx_i(s,Q)\le1$ for each $i$;
--   - $\sum_i\partial_Qx_i(s,Q)=1$.
--
--   Differences from the source:
--   - encoding: "its a.e. derivative ∂/∂Q xᵢ(s, Q)" → for a.e. Q ∈ [0, ∑ qᵢ] (Lebesgue), every trajectory is differentiable at Q and deriv is the derivative; reason: the a.e. derivative of an absolutely continuous function, made explicit
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.12, p. 46

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.12** (Absolute continuity; arXiv:2603.15963v2, Lemma A.12, p. 46). Let Assumptions A.9 and A.10 hold
and fix `s ∈ S`. For each `i` the trajectory `Q ↦ xᵢ(s, Q)` is nonnegative, nondecreasing and
1-Lipschitz on `[0, ∑ᵢ qᵢ]`. In particular it is absolutely continuous in `Q`, and its a.e.
derivative satisfies `0 ≤ ∂_Q xᵢ(s, Q) ≤ 1` for a.e. `Q` and `∑ᵢ ∂_Q xᵢ(s, Q) = 1` for a.e. `Q`.

**Formalization Note** "a.e." is with respect to Lebesgue measure on `[0, ∑ᵢ qᵢ]`; at almost every
such `Q` every trajectory is differentiable and `deriv` is its derivative. -/
theorem adl_trajectory_lipschitz {n : ℕ} (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (s : State n) :
    (∀ i, (∀ Q ∈ Set.Icc 0 s.totalQ, 0 ≤ F.x s Q i) ∧
      MonotoneOn (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      LipschitzOnWith 1 (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      AbsolutelyContinuousOnInterval (fun Q => F.x s Q i) 0 s.totalQ) ∧
    ∀ᵐ Q ∂(volume.restrict (Set.Icc 0 s.totalQ)),
      (∀ i, DifferentiableAt ℝ (fun Q => F.x s Q i) Q ∧
        0 ≤ deriv (fun Q => F.x s Q i) Q ∧ deriv (fun Q => F.x s Q i) Q ≤ 1) ∧
      ∑ i, deriv (fun Q => F.x s Q i) Q = 1 := by sorry

end RiskBasedADL
