-- Prove2me | Theorems.hex_0a.hex_a0.Thm_DynPrincipalAgent_HJB_eq_2_18
-- name    : DynPrincipalAgent.HJB.eq_2_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:01:14.738839+00:00
-- url     : https://prove2.me/theorems/0aa0bd04-8ead-59fa-8cfb-0e7b2001d255
-- title:
--   (2.18): $\mathcal A^\theta_{t,x}\neq\emptyset$ iff $x\le\overline L^\theta_t$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $t<T$, and let
--   $$\overline L^\theta_t=\int_t^Tf(\theta;s,C_0)\,ds$$
--   be the agent's utility from the maximal payment $\eta\equiv C_0$ (2.17). Then for every $x\in\mathbb R$,
--   $$\mathcal A^\theta_{t,x}\neq\emptyset\quad\Longleftrightarrow\quad x\le\overline L^\theta_t .$$
--   Here $\mathcal A^\theta_{t,x}$ (2.15) is the set of pairs $(\eta,Z)$ with $\eta\in\mathcal A^P_t$ and $Z\in\mathcal A^A_t$ for which the forward utility (2.14) started at $x$ satisfies $\mathcal X^{\theta;t,x,\eta,Z}_T=0$.
--
--   This is (2.18): $\overline L^\theta_t$ is the largest utility the principal can promise the agent. The source derives it from the comparison principle for the BSDE (2.13). Necessity: under the Girsanov measure $\mathbb P^{\theta,Z}$, $x=\mathbb E^{\theta,Z}\big[\int_t^T(f(\theta;s,\eta_s)-h(\theta;s,\alpha_s))ds\big]\le\overline L^\theta_t$, since $\eta\le C_0$ and $h\ge0$. Sufficiency is the deterministic contract of Lemma 3.4.
--
--   **Formalization Note** `M.InA S θ t x η Z` is membership in $\mathcal A^\theta_{t,x}$ for some continuous version of $\int Z\,dB$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.17)-(2.18), p. 10.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem eq_2_18 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type}
    [MeasurableSpace Ω] (S : Setting Ω) (t : ℝ≥0) (x : ℝ) (ht : t < M.T) :
    (∃ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z) ↔ x ≤ M.Lbar θ t := by sorry
end DynPrincipalAgent.HJB
