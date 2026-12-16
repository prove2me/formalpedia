-- Prove2me | Theorems.hex_14.hex_3b.Thm_Chemotaxis_Paper3_intervalDomainMSupToStrongBasinEntry
-- name    : Chemotaxis.Paper3.intervalDomainMSupToStrongBasinEntry
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:12:24.380776+00:00
-- url     : https://prove2.me/theorems/143bc8cf-e964-5a02-81f5-740bedf5113f
-- title:
--   Entry of solutions with data uniformly close to a linearly stable constant state into a strong fractional-norm ball, for the general-power chemotaxis system on the unit interval
-- statement:
--   Fix parameters $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$. The functions $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A positive classical solution is called global if it is a positive classical solution on $(0,T)$ for every $T>0$. A pair of constants $(u_*,v_*)$ is a constant steady state if $u_*>0$, $v_*\ge0$, $u_*(a-b\,u_*^{\alpha})=0$ and $\mu v_*=\nu u_*^{\gamma}$. For $n=0,1,2,\dots$ let $\lambda_n=n^{2}\pi^{2}$ be the Neumann eigenvalues of $-\partial_x^{2}$ on $[0,1]$ and put
--
--   $$
--   \omega_n=-\lambda_n+\frac{\chi_0\,\nu\,\gamma\,u_*^{\,m+\gamma-1}\,\lambda_n}{(1+v_*)^{\beta}(\mu+\lambda_n)}-a\alpha .
--   $$
--
--   A number $g>0$ is called a spectral gap of $(u_*,v_*)$ if $\omega_n\le -g$ for every $n\ge0$.
--
--   For $\sigma\in(\tfrac34,1)$ and a function $w$ on $[0,1]$, let $\hat w_n=c_n\int_0^1\bigl(w(x)-u_*\bigr)\cos(n\pi x)\,dx$, with $c_0=1$ and $c_n=2$ for $n\ge1$. We say $w-u_*$ belongs to the space $X^{\sigma}$ if $\sum_{n\ge0}(1+n^{2}\pi^{2})^{2\sigma}\hat w_n^{2}<\infty$, and then
--   $$
--   \|w-u_*\|_{\sigma}=\Bigl(\sum_{n\ge0}(1+n^{2}\pi^{2})^{2\sigma}\hat w_n^{2}\Bigr)^{1/2}.
--   $$
--   Let $R_*=R_*(\sigma,u_*,v_*,g)$ denote the explicit bootstrap radius determined by the parameters, $\sigma$, $u_*$, $v_*$ and $g$, defined as the minimum of an explicit local radius for the nonlinear terms in $X^{\sigma}$ and the number $1/(8A+1)$, where $A$ is an explicit constant built from the linearized smoothing constant, the nonlinear self-bound constant and a Gamma-function integral.
--
--   The statement is the following. For every $\sigma\in(\tfrac34,1)$, every constant steady state $(u_*,v_*)$ and every spectral gap $g>0$ of $(u_*,v_*)$, there exist $\delta>0$ and $t_0>0$ such that the following holds. Let $u_0$ be a continuous function on $[0,1]$ with $u_0>0$ on $(0,1)$ and $\sup_{x\in[0,1]}|u_0(x)-u_*|<\delta$. Let $(u,v)$ be a global positive classical solution whose initial trace is $u_0$, that is, for every $\varepsilon>0$ there is $\eta>0$ with $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ for all $t\in(0,\eta)$. Then
--
--   $$
--   u(t_0,\cdot)-u_*\in X^{\sigma}\qquad\text{and}\qquad \|u(t_0,\cdot)-u_*\|_{\sigma}\le \tfrac12\,R_*(\sigma,u_*,v_*,g).
--   $$
--
--   The constants $\delta$ and $t_0$ depend only on the parameters, $\sigma$, $u_*$, $v_*$ and $g$, and not on $u_0$ or on the solution.
--
--   The result is the entry step from a weak neighbourhood to a strong one. Near a constant steady state whose linearization has a spectral gap, every solution with data close in the supremum norm is carried, at one fixed time $t_0$, into the ball of radius $R_*/2$ in the fractional norm $\|\cdot\|_\sigma$. This ball lies inside the radius $R_*$ on which the subsequent strong-norm stability argument is run.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMWeakSupBasinEntry.lean, lines 284-379, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_74.hex_50.Def_Chemotaxis_Paper3_IntervalDomainStrongBasinEntryGeneralM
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainMSupToStrongBasinEntry
    (p : CM2Params) : IntervalDomainMSupToStrongBasinEntry p := by sorry
