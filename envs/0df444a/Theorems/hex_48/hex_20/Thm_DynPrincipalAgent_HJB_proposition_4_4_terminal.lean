-- Prove2me | Theorems.hex_48.hex_20.Thm_DynPrincipalAgent_HJB_proposition_4_4_terminal
-- name    : DynPrincipalAgent.HJB.proposition_4_4_terminal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:08.453736+00:00
-- url     : https://prove2.me/theorems/48203a05-3611-5cd8-8a04-7076224806c5
-- title:
--   Proposition 4.4: $u_1(\theta;T-,x)=0$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), and fix a type $\theta$. Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $x$ with $\underline L^\theta_T<x<0$,
--   $$u_1(\theta;T-,x)=\lim_{t\uparrow T}u_1(\theta;t,x)=0 .$$
--   Here $\underline L^\theta_T=R^\theta_T-c^\theta_T=-c^\theta_T$ is the lower barrier at the horizon.
--
--   This is the second boundary condition in (4.4) of Proposition 4.4. As $t\uparrow T$ the remaining horizon shrinks: the principal's reward is at least $-C_0(T-t)$, achieved by the contract of Lemma 3.4, and at most $C\sqrt{T-t}$ by the a priori estimate (2.20) and the bound on $u_0$ near $T$ (Lemma 3.6).
--
--   **Formalization Note** $u_1$ is `Model.u1`, and the left limit is `Tendsto` along `𝓝[<] T`. The measurability hypothesis on $s\mapsto I^h(\theta;s,0)$ makes the zero-sensitivity contracts admissible: their effort must have an Itô integral, which needs progressive measurability on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained. It holds whenever $h$ satisfies the standing assumptions on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.4, (4.4), p. 18 ("u1(θ; T−, x) = 0, ∀x ∈ (L̲θ_T, 0)"); proof on p. 27 ("u1(θ; t, x) ≥ −C0(T − t). Then lim_{t↑T} u1(θ; t, x) ≥ 0 ... u1(θ; t, x) ≤ C√(T − t) + ρ0(T − t). Send t ↑ T").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_4_terminal {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (x : ℝ) (hx1 : M.Lund θ M.T < x) (hx2 : x < 0) :
    Tendsto (fun s => M.u1 S θ s x) (𝓝[<] (M.T : ℝ)) (𝓝 0) := by sorry
end DynPrincipalAgent.HJB
