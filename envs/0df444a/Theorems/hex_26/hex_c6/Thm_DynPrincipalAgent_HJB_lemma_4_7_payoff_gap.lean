-- Prove2me | Theorems.hex_26.hex_c6.Thm_DynPrincipalAgent_HJB_lemma_4_7_payoff_gap
-- name    : DynPrincipalAgent.HJB.lemma_4_7_payoff_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:07:10.804809+00:00
-- url     : https://prove2.me/theorems/26c656c7-5081-5cba-9164-e3968546a4f3
-- title:
--   Lemma 4.7: $\underline u_0(t)-J_1\le\rho_0(\delta)+C\delta+C\,\mathbb P(\tau>t+\delta)$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$. Let $g$ be a function with $|g|\le K$ on $[0,T]$ and modulus of continuity $\rho_0$, that is, $|g(s)-g(s')|\le\rho_0(|s-s'|)$ on $[0,T]$, where $\rho_0$ is nondecreasing on $[0,\infty)$. It plays the role of $\underline u_0$, which has these properties by Lemma 3.6. Let $0\le t$ and $\delta>0$ with $t+2\delta\le T$, and write $T_\delta=T-\delta$.
--
--   On a probability space $(\Omega,\mu)$, let $\tau$ be a random time with $t\le\tau\le T$, and let $\bar\eta(\omega,\cdot)$ be a payment rate with $\bar\eta\le C_0$ on $[T_\delta,T]$. Consider the payoff of the contract in the proof of Lemma 4.7:
--   $$
--   P=\begin{cases} g(\tau)+\displaystyle\int_t^\tau\big[I^h(\theta;s,1)-C_0\big]ds, & \tau\le T_\delta,\\[2mm]
--   \displaystyle\int_t^{T_\delta}\big[I^h(\theta;s,1)-C_0\big]ds-\int_{T_\delta}^T\bar\eta_s\,ds, & \tau>T_\delta.\end{cases}
--   $$
--   Then
--   $$
--   \mathbb E^\mu\big[(g(t)-P)^+\big]\le\rho_0(\delta)+(\Lambda_0+C_0)\,\delta+\big(2K+(\Lambda_0+2C_0)T\big)\,\mu(\tau>t+\delta).
--   $$
--
--   This is the step "by considering the two cases $\{\tau\le t+\delta\}$ and $\{\tau>t+\delta\}$, it follows from (3.5) and Lemma 3.6 that $\underline u_0(t)-J_1\le\rho_0(\delta)+\delta+C\,\mathbb P^{\theta,1}(\tau>t+\delta)$" in the proof of Lemma 4.7. Here $\tau$ is the quitting time of the contract $(C_0,1)$ and $\bar\eta$ is the contract $\eta^{\theta;T_\delta,X_{T_\delta}}$ of Lemma 3.4. Combined with the bound $\mathbb P^{\theta,1}(\tau>t+\delta)\le C\sqrt\delta$ (`lemma_4_7_quit_prob`), it yields Lemma 4.7.
--
--   **Formalization Note** The payoff is stated pathwise. The bound is on the positive part, written as a lower integral of `ENNReal.ofReal`, and holds for every probability measure $\mu$. No integrability is assumed: the estimates on the integrals hold for Lean's junk value $0$ as well. The paper's term $\delta$ is made explicit as $(\Lambda_0+C_0)\delta$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Lemma 4.7, p. 42: "u0(t) − J1(θ;t,x,η,Z) = u0(t) − E^{θ,1}[u0(τ)1{τ≤Tδ} + 1{τ≤Tδ}∫_t^τ(Ih(θ;s,1) − C0)ds + 1{τ>Tδ}(∫_t^{Tδ}(Ih(θ;s,1) − C0)ds − ∫_{Tδ}^T η^{θ;Tδ,X_Tδ}_s ds)]. Note that t ≤ T2δ ... by considering the two cases {τ ≤ t+δ} and {τ > t+δ}, it follows from (3.5) and Lemma 3.6 that u0(t) − J1(θ;t,x,η,Z) ≤ ρ0(δ) + δ + C P^{θ,1}(τ > t+δ)".

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_payoff_gap {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (htδ : t + 2 * δ ≤ M.T)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ∂μ
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
        ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) * μ {ω | t + δ < τ ω} := by sorry
end DynPrincipalAgent.HJB
