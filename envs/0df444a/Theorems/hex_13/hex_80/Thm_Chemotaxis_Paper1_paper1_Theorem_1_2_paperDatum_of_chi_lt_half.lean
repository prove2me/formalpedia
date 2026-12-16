-- Prove2me | Theorems.hex_13.hex_80.Thm_Chemotaxis_Paper1_paper1_Theorem_1_2_paperDatum_of_chi_lt_half
-- name    : Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:09.026548+00:00
-- url     : https://prove2.me/theorems/1380d61f-683e-50ab-aafb-259b2987f2cc
-- title:
--   Conditional stability of travelling waves for a parabolic–elliptic chemotaxis system
-- statement:
--   Let $\chi\in\mathbb R$ be the chemotactic coefficient and let $m,\alpha,\gamma\ge 1$ be real exponents governing the chemotactic flux, logistic reaction and signal production, respectively. Assume the parameter regime
--   $$
--   (\chi<0\ \text{and}\ \alpha\le m+\gamma-1)\quad\text{or}\quad(0\le\chi<\chi_*\ \text{and}\ \alpha=m+\gamma-1),\qquad \chi_* = \min\left\{1,\frac{2m+2\gamma}{m^2+m+2\gamma}\right\}.
--   $$
--   Assume in addition that either $\chi\le 0$ or $0<\chi<\tfrac12$ and $\alpha=m+\gamma-1$. Set $q=1+|\chi|^{1/6}$ and let $b=q^{-1}$ be the upper endpoint of the weight interval. The result has three conclusions.
--
--   1. There exist a speed threshold family $s\colon\mathbb R\to\mathbb R$ and real constants $A,B\ge 0$, fixed before the speed and wave are chosen. For some $C>0$ and $\delta>0$, every real $\xi$ with $|\xi|<\delta$ satisfies
--   $$
--   |s(\xi)-(\gamma+\gamma^{-1})|\le C|\xi|^{1/6}.
--   $$
--   Here $\xi$ is the variable chemotactic coefficient in the threshold family, $C$ is the error constant and $\delta$ is the radius of the estimate. At the specified coefficient $\chi$, the threshold satisfies $q+q^{-1}\le s(\chi)$ and $A+2\sqrt{1+B}\le s(\chi)$.
--
--   2. For every real speed $c>s(\chi)$, define the lower and upper roots by
--   $$
--   r_\pm(c)=\frac{c-A\pm\sqrt{(c-A)^2-4(1+B)}}{2}.
--   $$
--   They satisfy $r_-(c)<b<r_+(c)$. The corrected open weight interval is $r_-(c)<\eta<b$, where $\eta$ is the real exponential weight rate.
--
--   3. For each such $c$, the stability conclusion is conditional on the wave and datum hypotheses below. Take any real-valued profiles $U,V$ on $\mathbb R$, representing the population density and signal in the coordinate $z=x-ct$, where $x$ is position and $t$ is time. Require $c>0$, $U>0$ and the travelling-wave equations
--   $$
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0
--   $$
--   at every $z\in\mathbb R$, where primes denote differentiation in $z$. Require $(U,V)\to(1,1)$ as $z\to-\infty$ and $(U,V)\to(0,0)$ as $z\to+\infty$. Require $U$ to be continuous and differentiable, $U'$ to be continuous and differentiable with limit zero at both ends, and $V$ and $V'$ to be differentiable. Let $M=1$ for $\chi\le 0$ and $M=(1-\chi)^{-1/\alpha}$ for $\chi>0$. At every $z$, require $V(z)\ge 0$, $|V(z)|\le M^\gamma$, $|V'(z)|\le M^\gamma$ and
--   $$
--   0<U(z)<\min\{M,e^{-\kappa z}\},\qquad \kappa=\frac{c-\sqrt{c^2-4}}{2}.
--   $$
--   Here $\kappa$ is the leading exponential decay rate. Require a real rate $\kappa_1$ with $\kappa<\kappa_1<1$ such that
--   $$
--   e^{(\kappa_1-\kappa)z}\left(\frac{U(z)}{e^{-\kappa z}}-1\right)\longrightarrow 0\qquad\text{as }z\to+\infty.
--   $$
--   For every real $\eta$ in the corrected open interval and every bounded, uniformly continuous, nonnegative initial density $u_0$ on $\mathbb R$, assume that $u_0$ is bounded below by a positive constant for all sufficiently negative $x$ and that
--   $$
--   \int_{\mathbb R}e^{2\eta x}|u_0(x)-U(x)|^2\,dx<\infty.
--   $$
--   Then there exist real-valued functions $u(t,x)$ and $v(t,x)$ giving the population density and signal of a global classical Cauchy solution. On every strip $0<t<T$ with $T>0$ and $x\in\mathbb R$, $u$ is differentiable in time and space, $v$ is differentiable in space, and the equations hold pointwise, with subscripts denoting partial derivatives.
--   $$
--   u_t=u_{xx}-\chi\partial_x(u^m v_x)+u(1-u^\alpha),\qquad v_{xx}-v+u^\gamma=0.
--   $$
--   The solution satisfies $u(t,x)>0$ for all $t>0$ and $x\in\mathbb R$, $u(0,x)=u_0(x)$ for every $x$, and $u(t,\cdot)\to u_0$ uniformly as $t\downarrow 0$. For every sufficiently large $t$, the weighted squared difference in the first limit below is integrable in $z$. The two convergence conclusions are
--   $$
--   \begin{aligned}
--   \lim_{t\to\infty}\int_{\mathbb R}e^{2\eta z}|u(t,z+ct)-U(z)|^2\,dz &= 0,\\
--   \lim_{t\to\infty}\sup_{x\in\mathbb R}|u(t,x)-U(x-ct)| &= 0.
--   \end{aligned}
--   $$
--
--   The result is a conditional nonlinear stability statement for an already specified wave. It supplies a speed threshold and a corrected range of exponential weights under which admissible initial perturbations yield a global Cauchy solution whose density approaches the given profile in both weighted $L^2$ and the uniform norm, in the frame moving at speed $c$ with no additional spatial shift.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.2, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosStabilityForPaperData.lean, lines 73-102, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.paper1_Theorem_1_2_paperDatum_of_chi_lt_half
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hbranch : p.χ ≤ 0 ∨ (0 < p.χ ∧ p.χ < 1 / 2 ∧ p.α = p.m + p.γ - 1)) :
    ∃ cStarStar : ℝ → ℝ,
      ∃ budget : WaveStabilityBudget p cStarStar,
        StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
        stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
        ∀ c : ℝ, cStarStar p.χ < c →
        ∀ U V : ℝ → ℝ,
          IsTravelingWave p c U V →
          TravelingWaveRegularity p c U V →
          HasStrictWaveUpperTailBound p c U →
          (∃ kappaOne, kappa c < kappaOne ∧ kappaOne < 1 ∧
            HasWaveRightTailAsymptotic c kappaOne U) →
          ∀ eta : ℝ, weightRootMinus c budget.A budget.B < eta →
            eta < stabilityWeightCap p →
            ∀ u₀ : ℝ → ℝ,
              PaperNonnegativeInitialDatum u₀ →
              StrictlyPositiveAtLeft u₀ →
              WeightedL2InitialCloseness eta u₀ U →
              ∃ u v : ℝ → ℝ → ℝ,
                IsGlobalCauchySolutionFrom p u₀ u v ∧
                CoMovingWeightedL2Convergence eta c u U ∧
                UniformMovingFrameConvergence c u U := by sorry
