-- Prove2me | Theorems.hex_0e.hex_08.Thm_DynPrincipalAgent_HJB_theorem_5_1_terminal_limit
-- name    : DynPrincipalAgent.HJB.theorem_5_1_terminal_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:04.030127+00:00
-- url     : https://prove2.me/theorems/0e08dd6a-5834-4efd-9660-dfb98aeccf78
-- title:
--   Theorem 5.1 (iv): $u_n(\theta;T-,x)=0$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), and fix a type $\theta$. Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $n$ and every $x$ with $\underline L^\theta_T<x<0$,
--   $$u_n(\theta;T-,x)=\lim_{t\uparrow T}u_n(\theta;t,x)=0 .$$
--   Here $u_n$ is the principal's value (5.1) when at most $n$ agents may quit.
--
--   This is the second boundary condition in (5.4) of Theorem 5.1 (iv), extending the case $n=1$ of Proposition 4.4. Near the horizon, $u_n(\theta;t,x)$ is squeezed between two bounds:
--
--   1. $-C_0(T-t)$, the reward of the deterministic contract of Lemma 3.4, under which the agent never quits;
--   2. $C\sqrt{T-t}$, from the a priori estimate (2.20) and the bound $\bar u_{n-1}(s)\le D\sqrt{T-s}$ on the previous new-hire value.
--
--   **Formalization Note** $u_n$ is `Model.uN n`, i.e. `uWith (ubarN (n-1))`; for $n=0$ this coincides with $u_1$ by natural-number subtraction. The left limit is `Tendsto` along `𝓝[<] T`. The measurability hypothesis on $s\mapsto I^h(\theta;s,0)$ makes the zero-sensitivity contracts admissible: their effort must be progressively measurable on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 5.1 (iv), (5.4), p. 28 ("un(θ; T−, x) = 0, ∀x ∈ (L̲θ_T, 0)"), proved as Proposition 4.4, p. 27 ("By the same arguments as in the previous section").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_5_1_terminal_limit {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (n : ℕ) (x : ℝ) (hx1 : M.Lund θ M.T < x)
    (hx2 : x < 0) :
    Tendsto (fun s => M.uN S n θ s x) (𝓝[<] (M.T : ℝ)) (𝓝 0) := by sorry
end DynPrincipalAgent.HJB
