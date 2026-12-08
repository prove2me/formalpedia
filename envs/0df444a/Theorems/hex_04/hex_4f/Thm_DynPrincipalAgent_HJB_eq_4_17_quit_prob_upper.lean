-- Prove2me | Theorems.hex_04.hex_4f.Thm_DynPrincipalAgent_HJB_eq_4_17_quit_prob_upper
-- name    : DynPrincipalAgent.HJB.eq_4_17_quit_prob_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:47:30.575257+00:00
-- url     : https://prove2.me/theorems/044f4e70-7277-56f2-b872-b7cbdfd1cfd9
-- title:
--   (4.17): $\mathbb P^{\theta,Z}(\tau<T)\le\Lambda_0(\overline L^\theta_t-x)$ near the upper barrier
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. Let $0\le t\le T$ and $x\le\overline L^\theta_t$, and let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ with continuation utility
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]\,dr+\int_t^s Z_r\,dB_r,\qquad X_T=0 .
--   $$
--   Let $\tau=\tau^{\theta;t,x,\eta,Z}=\inf\{s\in[t,T]:X_s\le\underline L^\theta_s\}\wedge T$ be the agent's quitting time, and let $\mathbb P^{\theta,Z}$ be the Girsanov measure of the effort $\alpha_s=I^h(\theta;s,Z_s)$. If $\tau$ is an $\mathbb F^t$-stopping time, then
--   $$
--   \mathbb P^{\theta,Z}\big(\tau<T\big)\ \le\ \Lambda_0\,\big(\overline L^\theta_t-x\big).
--   $$
--
--   An agent who starts at distance $\delta=\overline L^\theta_t-x$ below the upper barrier quits with probability $O(\delta)$. In the proof of Proposition 4.2 (i), estimate (4.17), this is applied at the time $\underline\tau$ when $X^x$ reaches $\overline L^\theta-\delta$, and gives $\mathbb P^{\theta,Z}_{\underline\tau}(\overline\tau<T)\le\Lambda_0\delta$. Two facts drive it. First, $f(\theta;r,C_0)-f(\theta;r,\eta_r)-\tilde H(\theta;r,Z_r)\ge0$. Second, the barriers are separated: $\overline L^\theta-\underline L^\theta\ge c^\theta\ge1/\Lambda_0$ by Assumptions 2.7 (i) and 3.1 (i).
--
--   **Formalization Note** The statement is the conditional estimate of the paper at a deterministic starting point $(t,x)$. The quitting time is `hitTime` (first time in $[t,T]$ with $X_s-\underline L^\theta_s\le0$). The stopping-time property of $\tau$ is assumed explicitly, because $X$ is defined from a fixed continuous version $J$ of $\int Z\,dB$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (i), p. 22, estimate (4.17): "0 ≤ E^{θ,Z}_τ[∫_τ^τ̄ (f(θ;r,C0) − f(θ;r,η_r) − H̃(θ;r,Z_r)) dr] = E^{θ,Z}_τ[1_{τ̄<T}[L^θ_τ̄ − L̄^θ_τ̄] + δ] ≤ −(1/Λ0) P^{θ,Z}_τ(τ̄ < T) + δ. Thus P^{θ,Z}_τ(τ̄ < T) ≤ Λ0 δ".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_quit_prob_upper {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t) (η Z J I : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | M.hitTime θ t x η Z J ω ≤ s}) :
    M.girsanov S t (M.alpha (fun _ _ => θ) Z) I {ω | M.hitTime θ t x η Z J ω < M.T}
      ≤ ENNReal.ofReal (M.Λ₀ * (M.Lbar θ t - x)) := by sorry
end DynPrincipalAgent.HJB
