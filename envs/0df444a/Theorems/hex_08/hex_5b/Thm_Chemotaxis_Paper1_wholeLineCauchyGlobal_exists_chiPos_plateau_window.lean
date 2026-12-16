-- Prove2me | Theorems.hex_08.hex_5b.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_exists_chiPos_plateau_window
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_exists_chiPos_plateau_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:02.948139+00:00
-- url     : https://prove2.me/theorems/085bea4c-5c39-5b85-8e9b-729b037c5cda
-- title:
--   Conditional eventual upper trapping on successive time windows for positive chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic mobility, logistic damping, and signal production, respectively, and let $\chi$ be the chemotactic sensitivity. Assume $0<\chi<1/2$, $\chi<\chi_*$ for the small-sensitivity threshold $\chi_*$ of the stable wave regime, and $\alpha=m+\gamma-1$. Let $c>0$ be a wave speed strictly above the corrected speed threshold for these parameters. Write $\kappa=(c-\sqrt{c^2-4})/2$ for the exponential decay rate and $M=(1-\chi)^{-1/\alpha}$ for the wave ceiling.
--
--   Let $U,V$ be the density and signal profiles on $\mathbb R$. With primes denoting spatial derivatives, they satisfy $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ everywhere. The profiles tend to $(1,1)$ at $-\infty$ and $(0,0)$ at $+\infty$. Assume $0<U(x)\le\min\{M,e^{-\kappa x}\}$ for every $x\in\mathbb R$. Assume also that $U$ is continuous and differentiable, $U'$ is continuous and differentiable and tends to zero at both infinities, and $V$ and $V'$ are differentiable. Require $V(x)\ge0$, $|V(x)|\le M^\gamma$, and $|V'(x)|\le M^\gamma$ for every $x$.
--
--   Let $A,B$ be the concrete nonnegative stability coefficients for the parameters and let $\Delta(c,A,B)$ be the discriminant of the associated perturbed quadratic. Assume the real weight exponent $\eta$ satisfies $(c-A-\sqrt{\Delta(c,A,B)})/2<\eta<1/(1+|\chi|^{1/6})$. Let $u_0$ be a nonnegative bounded uniformly continuous density on $\mathbb R$ and assume that $e^{2\eta x}|u_0(x)-U(x)|^2$ is integrable over $\mathbb R$. Write $u(t,x)$ for the density of the global whole-line Cauchy evolution from $u_0$ at time $t$ and position $x$. Let $h$ be its associated time increment, equal to half the segment duration, and put $t_n=(n+1)h$ for a natural-number index $n$. Denote by $H_{\kappa,Q}$ the scaled upper barrier with rate $\kappa$ and height parameter $Q$.
--
--   Under these hypotheses the result is conditional.
--
--   1. There exists a real $r>0$ such that $Q=M+r$ satisfies $M<Q$, $1<Q$, and $\chi Q^\gamma<1$.
--   2. For this same $Q$ there exists a natural number $N$ such that, for every natural number $n\ge N$ and every local time $s\in[0,h]$, the profile $x\mapsto u(t_n+s,x+c(t_n+s))$ is continuous and uniformly bounded on $\mathbb R$ and obeys
--
--   $$
--   0\le u\bigl(t_n+s,x+c(t_n+s)\bigr)\le H_{\kappa,Q}(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   The result supplies one admissible upper barrier for all sufficiently late moving-frame windows in the specified sequence.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosPlateauWindow.lean, lines 153-435, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_exists_chiPos_plateau_window
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    {c eta : ℝ} {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hroot : weightRootMinus c
      (weightConcreteStabilityBudget p hregime).A
      (weightConcreteStabilityBudget p hregime).B < eta)
    (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    ∃ r : ℝ, 0 < r ∧
      let Q := MChi p + r
      MChi p < Q ∧ 1 < Q ∧ p.χ * Q ^ p.γ < 1 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        InTimeWaveTrapSet (kappa c) Q
          (wholeLineCauchyGlobalStep p u₀)
          (fun s x => wholeLineCauchyGlobalU p u₀
            (((n : ℝ) + 1) * wholeLineCauchyGlobalStep p u₀ + s)
            (x + c * (((n : ℝ) + 1) *
              wholeLineCauchyGlobalStep p u₀ + s))) := by sorry
