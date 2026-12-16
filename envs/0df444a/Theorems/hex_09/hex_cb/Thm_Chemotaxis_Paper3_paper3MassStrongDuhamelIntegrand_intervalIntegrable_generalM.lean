-- Prove2me | Theorems.hex_09.hex_cb.Thm_Chemotaxis_Paper3_paper3MassStrongDuhamelIntegrand_intervalIntegrable_generalM
-- name    : Chemotaxis.Paper3.paper3MassStrongDuhamelIntegrand_intervalIntegrable_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:51:17.329116+00:00
-- url     : https://prove2.me/theorems/09cb17eb-c41c-52ce-98a8-95aa3ffa8541
-- title:
--   Conditional Bochner integrability of the mass-constrained Duhamel integrand for general flux exponents
-- statement:
--   Let $u$ be the cell density and $v$ the chemical concentration of a classical parabolic–elliptic chemotaxis solution on $[0,1]$ up to time $T>0$. For every time $s\in(0,T)$, assume $u(s,x)>0$ and $v(s,x)\ge0$ at every $x\in[0,1]$. Both spatial derivatives vanish at $x=0,1$. In the interior the equations are $u_s=u_{xx}-\chi_0\partial_x(u^m(1+v)^{-\beta}v_x)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial derivatives. The model parameters are a positive integer dimension parameter $N$, positive real exponents $\alpha,\gamma,m$, positive real chemical removal and production coefficients $\mu,\nu$, nonnegative real reaction coefficients $a,b$, a nonnegative real signal attenuation exponent $\beta$, and real chemotactic sensitivity $\chi_0$. Impose $a=b=0$ and retain arbitrary $m>0$.
--
--   Choose real times $\tau,t$ with $0<\tau\le t<T$ and a real regularity exponent $0<\sigma<1$. Let $(u_*,v_*)$ be a real constant equilibrium satisfying $u_*>0$, $v_*\ge0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. Assume a real spectral gap $g>0$, meaning that the linearized growth rate $\lambda_n$ of every nonconstant Neumann cosine mode $n\ge1$ satisfies $\lambda_n\le-g$. Let $R_n(s)$ be the exact modal remainder, obtained by subtracting $\lambda_n$ times the coefficient of $u(s,\cdot)-u_*$ from the full modal evolution. For every $s\in(\tau,t)$, assume $\sum_{n\ge0}|R_n(s)|^2<\infty$ and $\bigl(\sum_{n\ge0}|R_n(s)|^2\bigr)^{1/2}\le B$ for a fixed real bound $B\ge0$. Here $n$ indexes the Neumann modes and $n=0$ is the constant mode.
--
--   Let $F(s)$ be the modal remainder restricted to $(\tau,t)$ and to the nonconstant modes, propagated for the time lag $t-s$ by the diagonal factors $e^{(t-s)\lambda_n}$ and weighted by the order-$\sigma$ sectorial coefficient weight. Under the stated assumptions, the conditional conclusion is
--
--   $$
--   F\in L^1\bigl([\tau,t],\,\ell^2(\mathbb N_0;\mathbb C)\bigr).
--   $$
--
--   Here $L^1$ denotes Bochner integrability with respect to Lebesgue measure in time, and $\ell^2(\mathbb N_0;\mathbb C)$ is the Hilbert space of square-summable complex sequences indexed by the nonnegative integers. This result supplies the strong integral of the weighted nonlinear Duhamel term on the subspace with the constant mode removed.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalStrongDuhamelGeneralM.lean, lines 53-175, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_53.Def_Chemotaxis_Paper3_IntervalDomainMinimalStrongDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.paper3MassStrongDuhamelIntegrand_intervalIntegrable_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalIntegrable
      (paper3MassStrongDuhamelIntegrand
        p ha0 hb0 u v heq hgap hsigma hN) volume a t := by sorry
