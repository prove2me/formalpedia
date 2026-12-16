-- Prove2me | Theorems.hex_20.hex_00.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_reachablePastM_of_bounded
-- name    : Chemotaxis.Paper2.IntervalDomainMContinuation.reachablePastM_of_bounded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:51.401026+00:00
-- url     : https://prove2.me/theorems/20000fde-e58d-5299-b92a-065189eefbba
-- title:
--   Conditional continuation of a bounded positive classical solution beyond its time horizon for a chemotaxis system with exponent $m\ge 1$ on the unit interval
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. Assume $m\ge 1$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Let $T>0$. A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$ and their first spatial derivatives vanish at $x=0$ and $x=1$.
--
--   3. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and these derivatives are jointly continuous on $(0,T)\times[0,1]$. The functions $u$ and $v$ are themselves jointly continuous on $(0,T)\times[0,1]$.
--
--   4. The two equations hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   5. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   For a function $f:[0,1]\to\mathbb R$ write $\|f\|_\infty=\sup_{x\in[0,1]}|f(x)|$. Let $u_0:[0,1]\to\mathbb R$ be a continuous function for which there is a constant $\eta>0$ with $u_0(x)\ge\eta$ for all $x\in[0,1]$. Say that $u$ has initial trace $u_0$ if for every $\varepsilon>0$ there is $\delta>0$ such that $\|u(t,\cdot)-u_0\|_\infty<\varepsilon$ for all $t\in(0,\delta)$.
--
--   Assume that $(u,v)$ is a positive classical solution on $(0,T)$, that $u$ has initial trace $u_0$, and that $u$ is bounded before $T$, meaning that there is $M\in\mathbb R$ with
--
--   $$
--   \|u(t,\cdot)\|_\infty\le M\qquad\text{for all }t\in(0,T).
--   $$
--
--   Then there exist $T'>T$ and a positive classical solution $(\tilde u,\tilde v)$ on $(0,T')$ such that $\tilde u$ has initial trace $u_0$. The conclusion asserts the existence of such a pair on a strictly longer time interval and does not assert that it coincides with $(u,v)$ on $(0,T)$.
--
--   The result is a conditional continuation criterion. Under the uniform bound on $\|u(t,\cdot)\|_\infty$ before $T$, with exponent $m\ge 1$ and a continuous initial datum bounded below by a positive constant, the time horizon of positive classical solutions with initial trace $u_0$ can always be extended strictly beyond $T$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMContinuationExtension.lean, lines 160-265, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f4.hex_e6.Def_Chemotaxis_Paper2_IntervalDomainMBoundedReachability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMContinuation

theorem Chemotaxis.Paper2.IntervalDomainMContinuation.reachablePastM_of_bounded
    (p : CM2Params) (hm : 1 ≤ p.m)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    {T : ℝ} (hT : 0 < T)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbdd : IsPaper2BoundedBefore intervalDomainM T u) :
    ReachablePastM p u₀ T := by sorry
