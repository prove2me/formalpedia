-- Prove2me | Theorems.hex_38.hex_e2.Thm_DynPrincipalAgent_HJB_theorem_7_1_growth_lower
-- name    : DynPrincipalAgent.HJB.theorem_7_1_growth_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:31.290167+00:00
-- url     : https://prove2.me/theorems/38e229ab-6e55-550a-ba44-aca9bb6aeb1a
-- title:
--   Theorem 7.1 (7.5): $u^S_0(\theta;t,x)\ge-C_0(T-t)$ — admissible committed contract
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and $0\le t<T$, and assume that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Then for every $x\le\overline L^\theta_t$ there is an admissible committed contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with a version $I$ of the Itô integral $\int_t^\cdot I^h(\theta;s,Z_s)\,dB_s$ defining $\mathbb P^{\theta,Z}$, such that
--   $$
--   J_P(\theta;t,\eta)=\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]\ \ge\ -C_0\,(T-t).
--   $$
--   Consequently the principal's value for committed contracts (7.1) satisfies the lower growth bound in (7.5):
--   $$u^S_0(\theta;t,x)\ \ge\ -C_0(T-t),\qquad x\le\overline L^\theta_t .$$
--
--   The contract is the deterministic payment $\eta^{\theta;t,x}$ of Lemma 3.4 (i) with $Z\equiv0$. Then $\mathbb P^{\theta,0}=\mathbb P$ and the reward is $-\int_t^T\eta_s\,ds\ge-C_0(T-t)$, since $\eta\le C_0$.
--
--   **Formalization Note** The measurability hypothesis makes the effort $I^h(\theta;s,0)\mathbf 1_{[t,\infty)}(s)$ progressively measurable on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained. It holds whenever $h$ satisfies Assumption 2.2 on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), growth condition (7.5), p. 35: "for ∀t < T, x ≤ L̄^θ_t, −C0(T − t) ≤ u^S_0(θ; t, x) ≤ C√(ρ(T − t) − x(T − t))", with u^S_0 from (7.1), p. 34 (sup over A^θ_{t,x} of J_P(θ;t,η) from (2.22)). The proofs are omitted in the paper ("similar, actually easier than those in Sections 3 and 4"); they follow Proposition 4.4 (lower bound via the contract of Lemma 3.4) and the estimate (2.20).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_growth_lower {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) (x : ℝ)
    (hx : x ≤ M.Lbar θ t) :
    ∃ (η Z I : ℝ≥0 → Ω → ℝ), M.InA S θ t x η Z ∧
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
      -M.C₀ * ((M.T : ℝ) - t) ≤
        ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by sorry
end DynPrincipalAgent.HJB
