-- Prove2me | Theorems.hex_33.hex_bf.Thm_Chemotaxis_Paper3_weakRestartM_target_uniform_X2Rho_of_solution
-- name    : Chemotaxis.Paper3.weakRestartM_target_uniform_X2Rho_of_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:33.813033+00:00
-- url     : https://prove2.me/theorems/33bf8e92-b2db-5781-9b41-6b99f1a9fe84
-- title:
--   Conditional fractional Neumann regularity and norm bound at the target time
-- statement:
--   Let $N$ be the positive integer parameter of the model and take the spatial domain to be $[0,1]$. The real parameters satisfy $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$, with $\chi_0\in\mathbb R$. Here $a$ and $b$ are the logistic growth and damping coefficients, $\alpha$ is the logistic exponent, $\gamma$ is the signal production exponent, $\nu$ and $\mu$ are the signal production and decay coefficients, $m$ is the cell density exponent in the flux, and $\chi_0$ and $\beta$ are the sensitivity amplitude and attenuation exponent. Let $u(t,x)$ and $v(t,x)$ be the cell density and signal concentration of a classical solution up to time $H>0$. For every $0<t<H$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ on the closed interval. In the interior $0<x<1$ the equations at these times are
--   $$
--   u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives, and $u_x=v_x=0$ at both endpoints for $0<t<H$. Let $(u_\ast,v_\ast)$ be a spatially constant equilibrium with $u_\ast>0$, $v_\ast\ge 0$, $u_\ast(a-bu_\ast^\alpha)=0$, and $\mu v_\ast=\nu u_\ast^\gamma$.
--
--   The result is conditional on a restart window of length $T>0$ starting at time $s$, where $0<s\le T/4$, $s<T/2$, and $s+T<H$. Assume that the trajectory started at $u(s,\cdot)$ has a conjugate mild solution representation on $[0,T]$ with the prescribed lower and upper density bounds associated with $u_\ast$, and that this representation agrees with the classical restart trajectory. Require $|u(s+\tau,x)-u_\ast|\le 4\delta$ for every elapsed time $\tau\in[0,T]$ and every $x\in[0,1]$, where the real tolerance $\delta$ satisfies $0\le\delta\le u_\ast/16$ and $4\delta\le 1$. In addition, assume a full linear spectral gap of size $g>0$, meaning that the linearized growth rate about $(u_\ast,v_\ast)$ is at most $-g$ in every Neumann cosine mode, including the constant mode. Fix a real fractional exponent $0<\rho<1$.
--
--   Let $I$ be the identity and $\Delta_{\mathrm N}$ the Neumann Laplacian on $L^2(0,1)$, the space of square-integrable functions. For $n=0,1,\ldots$ let $\lambda_n=(n\pi)^2$ be the eigenvalue of $-\Delta_{\mathrm N}$ in mode $n$. Write $w_n$ for the coefficient of $u(T,\cdot)-u_\ast$ in the normalized cosine basis, whose constant mode is $1$ and whose modes for $n\ge 1$ are $\sqrt{2}\cos(n\pi x)$. Let $C$ be the strong smoothing constant of the linearized evolution for the given parameters, equilibrium, gap $g$, and exponent $\rho$. Let $B$ be the uniform $\ell^2$ bound for the full nonlinear residual coefficients on the open latter half of the restart window, and let $\mathcal M(C,\rho,g/2)$ denote the mass of the positive-time restart smoothing kernel with prefactor $C$, fractional exponent $\rho$, and decay rate $g/2$.
--
--   1. The perturbation $u(T,\cdot)-u_\ast$ belongs to the domain of $(I-\Delta_{\mathrm N})^\rho$, meaning that the weighted spectral energy is summable.
--
--   2. The square root of that energy obeys the stated bound, with $|w_n|$ the modulus of the coefficient.
--   $$
--   \sum_{n=0}^{\infty}(1+\lambda_n)^{2\rho}|w_n|^2<\infty,\qquad \left(\sum_{n=0}^{\infty}(1+\lambda_n)^{2\rho}|w_n|^2\right)^{1/2}\le 1+2C(T/4)^{-\rho}+B\,\mathcal M(C,\rho,g/2).
--   $$
--
--   The result supplies both membership in the fractional Neumann domain and a quantitative norm bound at the absolute time $T$, not at the restart endpoint $s+T$. The separate summability conclusion ensures that the bound concerns a finite spectral norm.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakWindowStrongSmoothing.lean, lines 137-258, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_ed.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowStrongSmoothing
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.weakRestartM_target_uniform_X2Rho_of_solution
    {p : CM2Params} {uStar vStar T delta gap rho H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hrho : 0 < rho) (hrho1 : rho < 1) :
    IntervalDomainX2SigmaPerturbation rho uStar (u T) ∧
      intervalDomainX2SigmaDistance rho uStar (u T) ≤
        paper3WeakWindowStrongSmoothingBoundGeneralM
          p uStar vStar T gap rho heq := by sorry
