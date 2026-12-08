-- Prove2me | Theorems.hex_39.hex_6c.Thm_DynPrincipalAgent_HJB_ito_stopped_process
-- name    : DynPrincipalAgent.HJB.ito_stopped_process
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:28:34.454627+00:00
-- url     : https://prove2.me/theorems/396cce8e-a163-5ea0-9b48-4461004c23c4
-- title:
--   Stopped Itô integral as a process: $J_s=I_{\tau\wedge(s\vee t)}-I_t$
-- statement:
--   Let $B$ be the Brownian motion of the setting, $\mathbb F^t$ the filtration of the shifted Brownian motion $B^t$, and $t<T$. Let $I=\int_0^\cdot G\,dB$ be the Itô integral of $G$ on $[0,T]$ for $\mathbb F^t$, with almost surely continuous paths on $[t,T]$, and let $\tau$ be an $\mathbb F^t$-stopping time with $t\le\tau\le T$. If $J$ is the Itô integral of the stopped integrand $G\,\mathbf 1_{(t,\tau]}$, then for every $s\in[0,T]$
--   $$
--   J_s=I_{\tau\wedge(s\vee t)}-I_t\qquad\text{almost surely.}
--   $$
--   In words: the Itô integral of the integrand cut at $\tau$ is, at each fixed time, the original integral stopped at $\tau$ and restarted from $t$.
--
--   This is the process form of the stopped-integral identity: it identifies the whole path of $\int_0^\cdot Z\mathbf 1_{[t,\tau)}\,dB$, not just its terminal value. It is needed to compute the agent's continuation value $W$ of a contract that is switched at a quitting time, as for the contract (4.13) of Lemma 4.7, which pays $(C_0,1)$ up to the stopping time $\tau^\delta$, and for the contract (4.15) in the proof of Proposition 4.2 (i).
--
--   **Formalization Note.** The Itô integral is the $L^2$ construction `Peng1990.SMP.IsItoIntegral`. The stopping-time property is stated directly as measurability of $\{\tau\le s\}$, with $\tau$ valued in $\mathbb R_{\ge0}$.
-- source:
--   Standard (e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Proposition 3.2.10 / Problem 3.2.27); used for the stopped contracts in J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13), proof of Proposition 4.2 (4.15).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_stopped_process {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    ∀ s ≤ T, J s =ᵐ[S.P] fun ω => I (min (τ ω) (max s t)) ω - I t ω := by sorry
end DynPrincipalAgent.HJB
