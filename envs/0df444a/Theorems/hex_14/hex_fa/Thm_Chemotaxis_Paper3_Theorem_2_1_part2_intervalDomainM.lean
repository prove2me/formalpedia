-- Prove2me | Theorems.hex_14.hex_fa.Thm_Chemotaxis_Paper3_Theorem_2_1_part2_intervalDomainM
-- name    : Chemotaxis.Paper3.Theorem_2_1_part2_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:15.107086+00:00
-- url     : https://prove2.me/theorems/14fa9245-f6b1-51a8-8193-c28c1af52385
-- title:
--   Conditional lower bounds for the cell density and chemical concentration on the unit interval
-- statement:
--   Let $x\in[0,1]$ be the spatial coordinate and $t$ denote time. The dimension parameter $N$ is a positive integer, and the spatial domain in this result is fixed to the unit interval. Let $\alpha,\gamma,m,\mu,\nu$ be positive real parameters. Here $\alpha$ is the exponent in the logistic damping factor, $\gamma$ is the exponent in chemical production, $m$ is the cell density exponent in the chemotactic flux, and $\mu$ and $\nu$ are the chemical decay and production coefficients. The real parameters $a,b,\chi_0,\beta$ denote the cell growth rate, logistic damping coefficient, chemotactic sensitivity coefficient, and sensitivity decay exponent, respectively.
--
--   The result is conditional on $a>0$, $b>0$, $\chi_0>0$, $m=1$, $\beta\ge 1$, and the strict sensitivity bound
--   $$
--   \chi_0<\frac{a}{\mu\Theta(\beta-1)},
--   \qquad \Theta(r)=r^r(1+r)^{-(1+r)}\quad(r\ge 0).
--   $$
--   Here $r$ is the argument of $\Theta$ and $0^0=1$ in this formula.
--
--   Under these conditions, take any real-valued pair $u,v$ on $\mathbb{R}\times[0,1]$ satisfying the following hypotheses, with $u$ the cell density and $v$ the chemical concentration. For every terminal time $T>0$, both functions are twice continuously differentiable in $x$ on $(0,1)$ at each $t\in(0,T)$ and continuously differentiable in $t$ on $(0,T)$ at each $x\in[0,1]$. Their time derivatives are jointly continuous on $(0,T)\times(0,1)$. For every $0<t<T$, one has $u(t,x)>0$ and $v(t,x)\ge 0$ at every $x\in[0,1]$. For $0<t<T$ and $0<x<1$, they satisfy
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   The subscripts $t$, $x$, and $xx$ denote the first time derivative and the first and second spatial derivatives, and $\partial_x$ denotes differentiation in space. For every $0<t<T$, both functions satisfy homogeneous Neumann conditions at $x=0$ and $x=1$, with their spatial derivatives vanishing from the right at $0$ and from the left at $1$. The cell density is eventually uniformly bounded in space, meaning that some finite real $M$ satisfies $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$.
--
--   Define the cell density threshold $L$ by
--   $$
--   L=\left(\frac{a-\chi_0\mu\Theta(\beta-1)}{b}\right)^{1/\alpha}.
--   $$
--   Then the two conclusions are as follows.
--
--   1. The long-time lower limit of the spatial infimum of the cell density satisfies
--   $$
--   L\le\liminf_{t\to+\infty}\inf_{x\in[0,1]}u(t,x).
--   $$
--
--   2. The long-time lower limit of the spatial infimum of the chemical concentration satisfies
--   $$
--   \frac{\nu}{\mu}L^\gamma\le\liminf_{t\to+\infty}\inf_{x\in[0,1]}v(t,x).
--   $$
--
--   The mathematical role of this result is to quantify conditional persistence for the specified class of global classical solutions. Each bound applies to a spatial infimum over the closed interval taken before the long-time lower limit, rather than to the solution at any prescribed time.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceLinearPart2GeneralM.lean, lines 39-42, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.Theorem_2_1_part2_intervalDomainM
    (p : CM2Params) :
    Theorem_2_1_part2 intervalDomainM p := by sorry
