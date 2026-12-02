-- Prove2me | Theorems.hex_03.hex_0b.Thm_DynPrincipalAgent_HJB_theorem_7_1_terminal
-- name    : DynPrincipalAgent.HJB.theorem_7_1_terminal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:18:45.556593+00:00
-- url     : https://prove2.me/theorems/030b98c9-f079-53e0-a72e-2a61dc7fe3ee
-- title:
--   Theorem 7.1 (7.4): $u^S_0(\theta;T-,x)=0$ for $x<0$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. For $0\le t<T$ and $x\le\overline L^\theta_t$ let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1). Then for every $x<0$,
--   $$
--   \lim_{t\uparrow T}u^S_0(\theta;t,x)=0 ,
--   $$
--   which is the terminal boundary condition $u^S_0(\theta;T-,x)=0$ in (7.4) of Theorem 7.1 (iii).
--
--   Note that $x\le\overline L^\theta_t$ for all $t$ close to $T$, since $\overline L^\theta_T=0$ and $\overline L^\theta$ is Lipschitz. The limit follows by squeezing between the growth bounds (7.5): $u^S_0(\theta;t,x)\ge-C_0(T-t)$ and $u^S_0(\theta;t,x)\le C\sqrt{(T-t)(T-2x)}$.
--
--   **Formalization Note** The value $u^S_0$ is written out as the supremum (`sSup`) of the set of rewards of admissible pairs $(\eta,Z)\in\mathcal A^\theta_{t,x}$ (`InA`), each paired with a version $I$ of the Itô integral defining $\mathbb P^{\theta,Z}$ (`girsanov`). Time runs in $\mathbb R_{\ge0}$ and the limit is along $t\uparrow T$ (`𝓝[<] T`). The measurability hypothesis makes the zero-sensitivity effort progressively measurable on the whole time axis, including $s>T$ where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (iii), boundary condition (7.4), p. 34: "u^S_0(θ; T−, x) = 0, ∀x < 0", with u^S_0 from (7.1), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_terminal {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (x : ℝ) (hx : x < 0) :
    Tendsto (fun t : ℝ≥0 => sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}) (𝓝[<] M.T) (𝓝 0) := by sorry
end DynPrincipalAgent.HJB
