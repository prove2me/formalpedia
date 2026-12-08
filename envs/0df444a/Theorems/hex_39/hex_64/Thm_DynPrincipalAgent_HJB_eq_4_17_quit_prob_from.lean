-- Prove2me | Theorems.hex_39.hex_64.Thm_DynPrincipalAgent_HJB_eq_4_17_quit_prob_from
-- name    : DynPrincipalAgent.HJB.eq_4_17_quit_prob_from
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:16:35.262728+00:00
-- url     : https://prove2.me/theorems/396400d2-68c4-5276-93d7-6a4171d6a062
-- title:
--   (4.17) from a random time: $\mathbb P^{\theta,Z}(A\cap\{\tau<T\})\le\Lambda_0\delta\,\mathbb P^{\theta,Z}(A)$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, a time $t<T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with quitting time $\tau$. Let $\mathbb P^{\theta,Z}$ be computed from an almost surely continuous version $I$ of $\int I^h(\theta;s,Z_s)\mathbf 1_{[t,T]}(s)\,dB_s$. Let $\sigma\in[t,T]$ be an optional time, and let $A\in\mathcal F_{\sigma+}$, i.e. $A\cap\{\sigma<s\}\in\mathcal F^t_s$ for all $s$. Suppose that almost surely on $A$ the agent has not quit before $\sigma$ and is within $\delta\ge0$ of the upper barrier:
--
--   $$
--   \sigma\le\tau,\qquad\overline L^\theta_\sigma-X_\sigma\le\delta .
--   $$
--
--   Then
--
--   $$
--   \mathbb P^{\theta,Z}\big(A\cap\{\tau<T\}\big)\le\Lambda_0\,\delta\;\mathbb P^{\theta,Z}(A).
--   $$
--
--   This is the conditional quitting-probability estimate (4.17) of the proof of Proposition 4.2 (i): on $\{\hat\tau=\bar\tau\}$, where the state has reached $\overline L^\theta-\delta$, it reads $\mathbb P^{\theta,Z}_{\hat\tau}(\tau<T)\le\Lambda_0\delta$. Here it is stated in integrated form over events of $\mathcal F_{\sigma+}$, without regular conditional probabilities.
--
--   **Formalization Note.** $\tau$ is the platform's `hitTime`. Neither $\tau$ nor $\sigma$ is assumed to be a stopping time; $\sigma$ is an optional time of the non-completed filtration $\mathbb F^t$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), (4.17), p. 22: on {τ̂ = τ̄}, P^{θ,Z}_{τ̂}(τ < T) ≤ Λ_0 δ.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_quit_prob_from {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T)
    {A : Set Ω} (hAσ : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω < s}))
    (hστ : ∀ᵐ ω ∂S.P, ω ∈ A → σ ω ≤ M.hitTime θ t x η Z J ω)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂S.P, ω ∈ A → M.Lbar θ (σ ω) - M.fwd θ t x η Z J (σ ω) ω ≤ δ) :
    M.girsanov S t (M.alpha (fun _ _ => θ) Z) I (A ∩ {ω | M.hitTime θ t x η Z J ω < M.T})
      ≤ ENNReal.ofReal (M.Λ₀ * δ) * M.girsanov S t (M.alpha (fun _ _ => θ) Z) I A := by sorry
end DynPrincipalAgent.HJB
