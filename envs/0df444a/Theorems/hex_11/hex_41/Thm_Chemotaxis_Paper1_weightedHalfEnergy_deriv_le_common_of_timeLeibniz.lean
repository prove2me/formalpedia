-- Prove2me | Theorems.hex_11.hex_41.Thm_Chemotaxis_Paper1_weightedHalfEnergy_deriv_le_common_of_timeLeibniz
-- name    : Chemotaxis.Paper1.weightedHalfEnergy_deriv_le_common_of_timeLeibniz
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:02:04.240597+00:00
-- url     : https://prove2.me/theorems/114147b1-d465-5c03-a9c8-747600c328f6
-- title:
--   Conditional differential bound for the weighted population half energy
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be the real exponents for chemotactic mobility, logistic saturation and signal production, respectively, and let $\chi\ne 0$ be the real chemotactic sensitivity. On $(0,T)\times\mathbb R$ with $T>0$, let the population $u$ and signal $v$ form a classical solution of $u_t=u_{yy}-\chi\partial_y(u^m v_y)+u(1-u^\alpha)$ and $v_{yy}-v+u^\gamma=0$, where $y$ is the laboratory coordinate. Here $u$ is differentiable in time and both fields are differentiable in space at every interior point, with the equations holding pointwise.
--
--   Take a positive wave speed $c$ strictly above the corrected speed threshold for the given parameters at their actual sensitivity $\chi$. Let $U$ and $V$ be the population and signal profiles of a traveling wave on $\mathbb R$. For every $x\in\mathbb R$ they satisfy $U(x)>0$, $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$, where primes denote spatial derivatives. The pair $(U,V)$ tends to $(1,1)$ as $x\to-\infty$ and to $(0,0)$ as $x\to+\infty$. Define $M_\chi=1$ for $\chi\le 0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ for $\chi>0$. Assume $U$ is continuous and differentiable with continuous differentiable derivative, $V$ is twice differentiable, $U'$ tends to zero at both infinities, and $0\le V$, $|V|\le M_\chi^\gamma$ and $|V'|\le M_\chi^\gamma$ everywhere. Require $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ for every $x$, where $\kappa(c)$ is the prescribed wave tail exponent at speed $c$.
--
--   Choose a real population bound $M\ge M_\chi$, a weight $0<\eta<1/(1+|\chi|^{1/6})$ and a time $0<t<T$. In the moving coordinate $x=y-cs$ at time $s$, put $\widetilde u(s,x)=u(s,x+cs)$ and $\widetilde v(s,x)=v(s,x+cs)$. Assume the two moving profiles at $t$ and the two wave profiles are all $C^2(\mathbb R)$. Require $0\le\widetilde u(t,x)\le M$ for every $x$ and $\widetilde v(t,\cdot)=G*\widetilde u(t,\cdot)^\gamma$, where $G(x)=e^{-|x|}/2$ is the whole-line Green kernel of $1-\partial_x^2$ and $*$ denotes spatial convolution.
--
--   Write $W(s,x)=e^{\eta x}(\widetilde u(s,x)-U(x))$ and $E(s)=\tfrac12\int_{\mathbb R}W(s,x)^2\,dx$. Assume $W(t,\cdot)^2$, $WW_{xx}$, $W_x^2$ and $W_xW$ at time $t$ are Lebesgue integrable, as is the combined density of the four lower-order terms in the corrected weighted population equation. Require both $WW_x$ and $W^2$ at time $t$ to tend to zero as $x\to-\infty$ and as $x\to+\infty$. Finally assume the time differentiation identity $E'(t)=\int_{\mathbb R}W(t,x)e^{\eta x}[u_t(t,x+ct)+c\widetilde u_x(t,x)]\,dx$. Subscripts denote partial derivatives and $E'$ denotes the time derivative.
--
--   Under these conditions, with $A$ and $B$ the prescribed nonnegative error budgets determined by the model parameters and the common bound $M$, the conditional estimate is
--   $$
--   E'(t)\le\bigl[\eta^2-(c-A)\eta+1+B\bigr]\int_{\mathbb R}W(t,x)^2\,dx.
--   $$
--
--   The estimate gives a scalar quadratic upper bound for the instantaneous rate of change of the weighted population half energy. It assumes the time differentiation identity and does not assert a sign for the quadratic coefficient.
-- source:
--   Chemotaxis/Paper1/Theorem12EnergyConstruction.lean, lines 344-537, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.weightedHalfEnergy_deriv_le_common_of_timeLeibniz
    (p : CMParams) {M T η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hχ : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hη : 0 < η) (hηcap : η < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (htime : deriv (weightedHalfEnergy η c u U) t =
      ∫ x, weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationT η
          (coMovingMaterialTime c u) t x)
    (hdiff_int : Integrable (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationXX η (coMovingPath c u) U t x))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η (coMovingPath c u) U t x) ^ 2))
    (hdrift_int : Integrable (fun x =>
      weightedPopulationX η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x))
    (hrem_int : Integrable
      (correctedRemainderDensity p η c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation η (coMovingPath c u) U t)
        (weightedPopulationX η (coMovingPath c u) U t)
        (weightedSignal η (coMovingPath c v) V t)
        (weightedSignalX η (coMovingPath c v) V t) t))
    (hdiff_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdiff_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulationX η (coMovingPath c u) U t x)
      atTop (𝓝 0))
    (hdrift_decay_bot : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atBot (𝓝 0))
    (hdrift_decay_top : Tendsto (fun x =>
      weightedPopulation η (coMovingPath c u) U t x *
        weightedPopulation η (coMovingPath c u) U t x)
      atTop (𝓝 0)) :
    deriv (weightedHalfEnergy η c u U) t ≤
      weightQuadratic c (weightCommonA p M) (weightCommonB p M) η *
        ∫ x, (weightedPopulation η
          (coMovingPath c u) U t x) ^ 2 := by sorry
