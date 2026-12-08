-- Prove2me | Theorems.hex_1c.hex_37.Thm_DynPrincipalAgent_HJB_quitting_time_aemeasurable
-- name    : DynPrincipalAgent.HJB.quitting_time_aemeasurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:21:15.119218+00:00
-- url     : https://prove2.me/theorems/1c37f42a-12df-549a-b557-b1da700251b2
-- title:
--   The quitting time $\tau^{\theta;t,x,\eta,Z}$ of (3.9) is a random variable
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, $t\le T$, a level $x$, and an admissible pair $(\eta,Z)\in\mathcal A^\theta_{t,x}$ together with a continuous version $J$ of $\int Z\,dB$. Then the agent's quitting time (3.9),
--   $$
--   \tau^{\theta;t,x,\eta,Z}=\inf\big\{s\ge t:\ \mathcal X^{\theta;t,x,\eta,Z}_s=\underline L^\theta_s\big\}\wedge T,
--   $$
--   is a random variable: it is almost everywhere equal to a measurable function of $\omega$ (with respect to $\mathbb P$).
--
--   The quitting time enters every value function with quitting, (3.9), (5.1), (6.1), through the terms $g(\tau)\mathbf 1_{\{\tau<T\}}$. This lemma is what makes those terms genuine random variables whose expectations under $\mathbb P^{\theta,Z}\ll\mathbb P$ can be compared.
--
--   **Formalization Note** The quitting time is `Model.hitTime`, the first time in $[t,T]$ at which $\mathcal X_s-\underline L^\theta_s\le0$ (and $T$ if there is none). Measurability follows from the a.s. continuity of $s\mapsto\mathcal X_s-\underline L^\theta_s$ on $[t,T]$: the Lebesgue drift integral, the continuous version $J$, and the $\Lambda_1$-Lipschitz barrier of Assumption 3.1 are all continuous. Each event $\{\tau\le r\}$ is then a.s. equal to a countable combination of the events $\{\mathcal X_q-\underline L^\theta_q<1/(k+1)\}$, $q$ rational.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (3.9), p. 15 (quitting time τ^{θ;t,x,η,Z} := inf{s ≥ t : X^{θ;t,x,η,Z}_s = L^θ_s} ∧ T) and (3.4), p. 13; used in J1 of (3.9) and in (5.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem quitting_time_aemeasurable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) :
    AEMeasurable (M.hitTime θ t x η Z J) S.P := by sorry
end DynPrincipalAgent.HJB
