-- Prove2me | Theorems.hex_31.hex_f4.Thm_Chemotaxis_Paper1_wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_chi_pos_natural
-- name    : Chemotaxis.Paper1.wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_chi_pos_natural
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:06.933344+00:00
-- url     : https://prove2.me/theorems/31f4ec6a-a212-55ad-af9e-9ef7aecde2f2
-- title:
--   Conditional weighted energy inequality at a prescribed time for positive chemotactic sensitivity
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the parameters of the parabolic–elliptic chemotaxis system on $\mathbb R$. The flux exponent $m$, logistic exponent $\alpha$, and signal production exponent $\gamma$ are at least one. The chemotactic sensitivity satisfies $0<\chi<\chi_*$, where $\chi_*$ is the positive-sensitivity threshold in the stable-wave regime, and $\alpha=m+\gamma-1$. Let $u_0$ be nonnegative, bounded, and uniformly continuous on $\mathbb R$, and let $u(t,x)$ be the density of the global Cauchy solution with initial datum $u_0$. Fix $t>0$ and a real bound $M$ such that $M_\chi\le M$ and $u(t,x)\le M$ for every $x\in\mathbb R$, where $M_\chi=(1/(1-\chi))^{1/\alpha}$. Choose a real weight exponent $\eta$ with $0<\eta<1$ and $\eta<(1+|\chi|^{1/6})^{-1}$.
--
--   Let the wave speed $c>0$ be strictly above the corrected required speed for $p$ at its actual sensitivity $\chi$. Let the density and signal profiles $U,V\colon\mathbb R\to\mathbb R$ satisfy $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$ everywhere. The pair $(U,V)$ tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$. For every $y\in\mathbb R$, require $0<U(y)\le\min\{M_\chi,e^{-\kappa(c)y}\}$, where $\kappa(c)$ is the wave tail exponent at speed $c$. Require $U,U',V,V'$ to be differentiable, $U,U',U''$ to be continuous, and $U'$ to tend to zero at both infinities. Also require $V(y)\ge0$ and $|V(y)|,|V'(y)|\le M_\chi^\gamma$ for every $y$. Primes denote spatial derivatives.
--
--   Assume that real constants $L,D,E,K,F,B$ bound the indicated quantities at every $y$. The bounds are $|U'(y)/U(y)|\le L$, $|U'(y)|\le D$, and $|U''(y)|\le E$. The physical wave flux $J=U^mV'$ is differentiable everywhere with continuous derivative and satisfies $|J(y)|\le K$ and $|J'(y)|\le F$. The shifted logistic source $R=U+U(1-U^\alpha)$ is continuous and satisfies $|R(y)|\le B$. Require $L,D,F,B\ge0$. Write $S(r)=e^{r(\partial_{xx}-1)}$ for the damped whole-line heat operator at positive time $r$, with $\partial_{xx}$ denoting the spatial second derivative. For every $q>0$ and every $x\in\mathbb R$, require $r\mapsto[\partial_xS(r)J](x+cr)$ to be Lebesgue integrable on $[0,q]$, where $\partial_x$ denotes spatial differentiation before evaluation. Assume also $\int_{\mathbb R}e^{2\eta x}|u_0(x)-U(x)|^2\,dx<\infty$.
--
--   Under these assumptions, the conditional estimate for the moving-frame energy $\mathcal E(s)=\int_{\mathbb R}e^{2\eta x}|u(s,x+cs)-U(x)|^2\,dx$, normalized as twice the half-energy at time $s$, is
--   $$
--   \mathcal E'(t)\le 2\bigl[\eta^2-(c-A_{p,M})\eta+1+B_{p,M}\bigr]\mathcal E(t).
--   $$
--   Here $\mathcal E'$ denotes the time derivative. The quantities $A_{p,M}$ and $B_{p,M}$ are the common corrected drift and zeroth-order error budgets determined by $p$ and $M$, and $B_{p,M}$ is distinct from the bound $B$ on the shifted wave source.
--
--   The inequality controls the instantaneous growth of the weighted squared distance from the wave at the prescribed time. The density bound by $M$ is required at that time only, and the estimate does not assert that the quadratic coefficient is negative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGlobalEnergyChiPosNatural.lean, lines 22-168, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_8a.hex_ff.Def_Chemotaxis_Paper1_Theorem12EnergyConstruction
import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyGlobal_weightedEnergy_deriv_le_common_of_target_bound_chi_pos_natural
    (p : CMParams) (hstable : StableWaveParameterRegime p) (hchi_pos : 0 < p.χ)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    {M Blog eta c t D E Kflux FD B : ℝ}
    (ht : 0 < t) (hMChi : MChi p ≤ M)
    (htarget : ∀ x, wholeLineCauchyGlobalU p u₀ t x ≤ M)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hetaCap : eta < stabilityWeightCap p)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hinitial : WeightedL2InitialCloseness eta u₀.1 U) :
    deriv (weightedEnergy eta c
      (wholeLineCauchyGlobalU p u₀) U) t ≤
      2 * weightQuadratic c (weightCommonA p M)
        (weightCommonB p M) eta *
        weightedEnergy eta c (wholeLineCauchyGlobalU p u₀) U t := by sorry
