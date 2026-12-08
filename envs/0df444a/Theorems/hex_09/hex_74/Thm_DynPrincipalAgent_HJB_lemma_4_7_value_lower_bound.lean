-- Prove2me | Theorems.hex_09.hex_74.Thm_DynPrincipalAgent_HJB_lemma_4_7_value_lower_bound
-- name    : DynPrincipalAgent.HJB.lemma_4_7_value_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:42:21.098874+00:00
-- url     : https://prove2.me/theorems/09745302-acf5-5eed-9571-07cf31fe5e31
-- title:
--   Lemma 4.7, (4.14): the contract (4.13) nearly attains $\underline u_0(t)$ in $J_1$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. Let $\delta\in(0,1]$ and $t\ge0$ satisfy $t+2\delta\le T$ and $(1+\Lambda_1+3\Lambda_0)\delta<1/\Lambda_0$. Let the initial state $x$ satisfy
--
--   $$
--   \underline L^\theta_t\le x\le\underline L^\theta_t+\delta,\qquad x\le\overline L^\theta_t .
--   $$
--
--   Let $g$ be a measurable function with $|g|\le K$ on $[0,T]$ and $|g(s)-g(s')|\le\rho_0(|s-s'|)$ on $[0,T]$, where $\rho_0$ is nondecreasing on $[0,\infty)$; in the paper $g=\underline u_0$. Assume that a version $I$ of $\int I^h(\theta;s,1)\mathbf 1_{[t,T]}(s)\,dB_s$ with almost surely continuous paths on $[t,T]$ is given, and that $s\mapsto I^h(\theta;s,0)$ is measurable.
--
--   Then the problem $J_1$ of (3.9) at $(t,x)$, with new-hire value $g$, has a value $v$ (an element of the value set whose supremum is $u_1$), namely
--
--   $$
--   v=\mathbb E^{\theta,\tilde Z}\Big[\int_t^{\tilde\tau}\big[I^h(\theta;s,\tilde Z_s)-\tilde\eta_s\big]ds+g(\tilde\tau)\mathbf 1_{\{\tilde\tau<T\}}\Big],
--   $$
--
--   attained by the corrected concatenated contract $(\tilde\eta,\tilde Z)$ of (4.13), with quitting time $\tilde\tau$. This value satisfies
--
--   $$
--   g(t)-v\le\rho_0(\delta)+(\Lambda_0+C_0)\delta+\big(2K+(\Lambda_0+2C_0)T\big)\Big(c_1\sqrt\delta+\frac{e^{\Lambda_0^2T/2}\sqrt{2\delta}}{1/\Lambda_0-(1+\Lambda_1+3\Lambda_0)\delta}\Big),
--   $$
--
--   where $c_1=2\big((1+\Lambda_1+2\Lambda_0)+\Lambda_0\big)+2e^{2\Lambda_0^2}$.
--
--   This is the estimate (4.14) of Lemma 4.7, $\underline u_0(t)-J_1(\theta;t,x,\eta^{\theta;t,x},Z^{\theta;t,x})\le C\rho_0(\delta)$, with the $\sqrt\delta$ terms of the paper's proof written out. Combined with $u_1\ge v$, it gives the lower bound $u_1(\theta;t,x)\ge\underline u_0(t)-C\rho_0(\delta)-C\sqrt\delta$ near the lower barrier. That bound is used for the boundary behaviour in Proposition 4.2 and for Theorem 4.5.
--
--   **Formalization Note.** The value set is the platform's `valSetWith`; its elements are genuine expectations, with the payoff integrable under the Girsanov measure $\mathbb P^{\theta,\tilde Z}$. The measurability of $s\mapsto I^h(\theta;s,0)$ is needed only to show that the agent's effort under (4.13) is progressively measurable on all of $[0,\infty)$, as the platform's Itô integral requires: after $T$ the contract has $Z=0$, and $I^h(\theta;s,\cdot)$ is otherwise unconstrained for $s>T$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, Lemma 4.7, (4.13)-(4.14), p. 18 and its proof pp. 42-43; J_1 and u_1 of (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_value_lower_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (hIh0 : Measurable fun s : ℝ => M.Ih θ s 0)
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ) (hgm : Measurable g)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) :
    ∃ v ∈ M.valSetWith S g θ t x, g t - v ≤ ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
      (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
        ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ +
          Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ)) := by sorry
end DynPrincipalAgent.HJB
