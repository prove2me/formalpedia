-- Prove2me | Theorems.hex_40.hex_a5.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
-- name    : Chemotaxis.Paper3.intervalDomainX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:00:10.749572+00:00
-- url     : https://prove2.me/theorems/40a5e69d-1ec7-51d8-96e9-c29198de812a
-- title:
--   Conditional fractional spectral smoothing from square-summable restart data for a general chemotactic flux exponent
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a classical solution on $[0,1]$ up to a finite time $T>0$. For every $0<s<T$, one has $u>0$ and $v\ge 0$ on the closed interval. In the interior $0<x<1$, the pointwise equations are $u_s=u_{xx}-\chi_0\partial_x(u^m(1+v)^{-\beta}v_x)+u(r-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote time or spatial derivatives. Both $u_x$ and $v_x$ vanish at $x=0$ and $x=1$ for $0<s<T$. The parameter set includes a positive integer $N$, while the spatial domain here is the unit interval. The flux exponent $m$, logistic exponent $\alpha$, signal production exponent $\gamma$, signal degradation coefficient $\mu$, and signal production coefficient $\nu$ are positive. The logistic growth and damping coefficients $r$ and $b$ and the sensitivity exponent $\beta$ are nonnegative. The chemotactic sensitivity prefactor $\chi_0$ is real.
--
--   Fix a restart time $a$ and an observation time $t$ satisfying $0<a<t<T$, and a fractional order $0<\sigma<1$. Let $u_*>0$ and $v_*\ge 0$ be spatially constant equilibrium values with $u_*(r-bu_*^\alpha)=0$ and $\mu v_*=\nu u_*^\gamma$. Assume a full linearized spectral gap $g>0$, so the linearized growth rate of every Neumann cosine mode, including the constant mode, is at most $-g$. For each time $s$, let $c_n(s)$ be the cosine coefficient of $u(s,\cdot)-u_*$ in mode $n=0,1,\ldots$, and let $F_n(s)$ be the exact residual in the evolution of that coefficient for the flux with exponent $m$, after subtracting the full linearized growth rate times $c_n(s)$. For a sequence $z=(z_n)$, set $\|z\|_{\ell^2}=(\sum_{n\ge 0}|z_n|^2)^{1/2}$ when the sum is finite. Assume that $c(a)=(c_n(a))$ is square summable. Assume also that for every $s\in(a,t)$ the residual sequence $F(s)=(F_n(s))$ is square summable and $\|F(s)\|_{\ell^2}\le B$, where $B\ge 0$ is a fixed bound.
--
--   Write $X_2^\sigma=D((I-\Delta_N)^\sigma)$ for the Hilbert space associated with the fractional power of the identity $I$ minus the Neumann Laplacian $\Delta_N$ on $[0,1]$. Membership of the perturbation at time $t$ means that $\sum_{n\ge 0}(1+\lambda_n)^{2\sigma}|c_n(t)|^2$ is finite, where $\lambda_n=(n\pi)^2$. Write $D_\sigma(u(t,\cdot))$ for the square root of this sum. Set $d=g/2$ and let $C=(\sigma/[e g/(2(g+H))])^\sigma$ be the linear smoothing constant, where $H=1+|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|$ and $e$ is the base of the natural exponential. With $\Gamma$ denoting the Euler gamma function, $C(d^{-1}+d^{\sigma-1}\Gamma(1-\sigma))$ is the infinite-time mass of the exponentially damped smoothing kernel with regular and singular terms.
--
--   Under these additional assumptions, the conditional conclusions are
--
--   1. The perturbation $u(t,\cdot)-u_*$ belongs to $X_2^\sigma$.
--
--   2. Its spectral distance satisfies
--   $$
--   D_\sigma\bigl(u(t,\cdot)\bigr)\le C(t-a)^{-\sigma}\exp\bigl(-d(t-a)\bigr)\|c(a)\|_{\ell^2}+BC\bigl(d^{-1}+d^{\sigma-1}\Gamma(1-\sigma)\bigr).
--   $$
--
--   The result yields fractional spectral regularity at a later time for the nonlinear density factor $u^m$ in the chemotactic flux. It quantifies separately the contribution from the square-summable restart coefficients and the contribution from the uniformly bounded residual on the intervening open time interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongDuhamelL2StartGeneralM.lean, lines 16-201, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_4a.hex_8d.Def_Chemotaxis_Paper3_IntervalDomainFullModeDuhamel
import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator

theorem Chemotaxis.Paper3.intervalDomainX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hma0 : Summable fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff uStar (u a) n‖ ^ 2)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalDomainX2SigmaPerturbation sigma uStar (u t) ∧
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma * (t - a) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - a)) *
            coeffL2Norm
              (intervalDomainPerturbationCosineCoeff uStar (u a)) +
        B * restartedKernelMassPositive
          (unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma) sigma (gap / 2) := by sorry
