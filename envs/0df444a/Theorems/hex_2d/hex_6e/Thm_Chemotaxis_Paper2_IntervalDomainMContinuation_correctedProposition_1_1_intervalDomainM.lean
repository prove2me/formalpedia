-- Prove2me | Theorems.hex_2d.hex_6e.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_correctedProposition_1_1_intervalDomainM
-- name    : Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:16.854512+00:00
-- url     : https://prove2.me/theorems/2d6e1fd6-620f-5dfa-b422-6e0678126007
-- title:
--   Overlap uniqueness and maximal continuation on the unit interval with a conditional upper-tail criterion
-- statement:
--   Fix a positive integer parameter $N$ and real coefficients $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$ with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. The chemotactic coefficient $\chi_0$ has no sign restriction. The spatial domain is the closed unit interval $I=[0,1]$, regardless of the parameter $N$. For every continuous real-valued initial population profile $u_0$ on $I$ with $\sup_{x\in I}|u_0(x)|<\infty$ and with some $\eta>0$ satisfying $u_0(x)\ge\eta$ for every $x\in I$, consider the population density $u$ and chemical concentration $v$ governed by
--
--   $$
--   \begin{aligned}
--    u_t &= u_{xx}-\chi_0\,\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--    0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--
--   Here $t$ denotes time, $x$ denotes position, and the subscripts and $\partial_x$ denote the indicated partial derivatives. The exponent $m$ governs the population dependence of the chemotactic flux and $\beta$ governs its attenuation by the chemical. The coefficients $a$ and $b$ govern linear growth and nonlinear damping, respectively, with damping exponent $\alpha$. The coefficients $\mu$ and $\nu$ govern chemical removal and production, respectively, with production exponent $\gamma$.
--
--   On a horizon $T>0$, the equations hold for $0<t<T$ and $0<x<1$. At each such time both spatial profiles are twice continuously differentiable on $(0,1)$. At every fixed $x\in I$ both time profiles are continuously differentiable on $(0,T)$, and the time derivative of $u$ is jointly continuous on the open space-time interior. For every $0<t<T$ and $x\in I$ one has $u(t,x)>0$ and $v(t,x)\ge 0$. Both profiles satisfy homogeneous Neumann conditions at both endpoints, meaning their right-hand spatial derivatives vanish at $0$ and their left-hand spatial derivatives vanish at $1$. The initial trace is prescribed only for $u$ and is uniform on $I$. For every $\varepsilon>0$ there is a $\delta>0$ such that $\sup_{x\in I}|u(t,x)-u_0(x)|<\varepsilon$ whenever $0<t<\delta$.
--
--   1. For any two positive horizons $T_1,T_2$ and any two classical solution pairs $(u_1,v_1)$ and $(u_2,v_2)$ on those horizons with the prescribed trace, $u_1(t,x)=u_2(t,x)$ and $v_1(t,x)=v_2(t,x)$ for every $0<t<\min\{T_1,T_2\}$ and every $x\in I$.
--
--   2. Let $\mathcal H$ be the set of positive real horizons $T$ on which a classical solution pair with the prescribed trace exists. Either $\mathcal H$ is unbounded above and there is a single pair with that trace which is classical on every positive finite horizon, or $\mathcal H$ is bounded above and there is a classical pair with that trace on the horizon $T_*=\sup\mathcal H$. In the bounded case its population satisfies at least one of the following two alternatives.
--
--   $$
--   \begin{aligned}
--    &\bigl[\forall M\in\mathbb R\;\forall S\in(0,T_*)\;\exists t\in(S,T_*)\;\exists x\in(0,1)\quad u(t,x)>M\bigr]\\
--    &\qquad\lor\\
--    &\bigl[\forall d>0\;\forall S\in(0,T_*)\;\exists t\in(S,T_*)\;\exists x\in(0,1)\quad u(t,x)<d\bigr].
--   \end{aligned}
--   $$
--
--   Here $S$ is the starting time of an arbitrary tail before $T_*$, $M$ is an arbitrary real upper threshold, and $d$ is an arbitrary positive lower threshold. Conditional on the additional assumption $m\ge 1$, the first alternative holds in the bounded case.
--
--   Overlap uniqueness identifies both components throughout their common lifetimes, including at the spatial endpoints. The corrected continuation statement realizes the finite horizon exactly at the supremum of all reachable horizons and locates the obstruction in every time tail approaching that endpoint, rather than merely somewhere during the solution lifetime.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 1.1, PDF p. 6 / Chen–Ruau–Shen II (arXiv 2604.02599v1), Proposition 1.1, PDF p. 5.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMMaximalContinuationAlternative.lean, lines 376-382, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_28.hex_9c.Def_Chemotaxis_Paper2_IntervalDomainMMaximalContinuationAlternative
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMContinuation
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMContinuation.correctedProposition_1_1_intervalDomainM
    (p : CM2Params) :
    CorrectedProposition_1_1_intervalDomainM p := by sorry
