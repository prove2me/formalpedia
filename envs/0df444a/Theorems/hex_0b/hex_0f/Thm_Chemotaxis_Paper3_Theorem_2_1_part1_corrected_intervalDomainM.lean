-- Prove2me | Theorems.hex_0b.hex_0f.Thm_Chemotaxis_Paper3_Theorem_2_1_part1_corrected_intervalDomainM
-- name    : Chemotaxis.Paper3.Theorem_2_1_part1_corrected_intervalDomainM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:51.250448+00:00
-- url     : https://prove2.me/theorems/0b0f3b33-286e-5c2f-b371-6b23579c8ab7
-- title:
--   Conditional persistence for a parabolic–elliptic chemotaxis system on the unit interval
-- statement:
--   Let $N$ be a positive integer parameter, with the spatial domain fixed independently as the unit interval with interior $(0,1)$ and endpoints $0$ and $1$. Let $\alpha,\gamma,m,\mu,\nu$ be positive real parameters, let $a,b,\beta$ be nonnegative real parameters, and let $\chi_0$ be a real parameter with no sign restriction. Here $a$ is the linear growth coefficient, $b$ is the damping coefficient, $\alpha$ is the exponent in the damping factor, $\gamma$ is the signal production exponent, $\nu$ is the signal production coefficient, $\mu$ is the signal decay coefficient, $m$ is the density exponent in the chemotactic flux, $\beta$ is the signal attenuation exponent, and $\chi_0$ is the chemotactic sensitivity coefficient.
--
--   The result is conditional on $m\ge 1$ and on either $a=b=0$ or both $a>0$ and $b>0$. For any real-valued functions $u$ and $v$ of time $t\in\mathbb R$ and position $x\in[0,1]$, suppose that the population density $u$ and the signal concentration $v$ form a global classical solution of
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi_0\partial_x\left(\frac{u^m v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= v_{xx}-\mu v+\nu u^\gamma
--   \end{aligned}
--   $$
--   for $t>0$ and $0<x<1$. Subscripts denote partial derivatives, and $\partial_x$ denotes spatial differentiation. The homogeneous Neumann conditions require the right spatial derivatives of both functions at $0$ and their left spatial derivatives at $1$ to vanish for every $t>0$. On every time interval $(0,T)$ with $T>0$, both functions are twice continuously differentiable in the interior spatial variable at each fixed time and continuously differentiable in time at each fixed point of $[0,1]$. The time derivative of $u$ is also jointly continuous on $(0,T)\times(0,1)$. Assume $u(t,x)>0$ and $v(t,x)\ge 0$ for every $t>0$ and $x\in[0,1]$. Assume further that there exists a real constant $M$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$.
--
--   For $w=u$ or $w=v$, write $L_w=\liminf_{t\to\infty}\inf_{x\in[0,1]}w(t,x)$ for the lower limit in time of the spatial infimum over the closed interval. For every such solution there exists a real number $\delta_u>0$ such that both bounds hold
--   $$
--   \delta_u\le L_u,\qquad \frac{\nu}{\mu}L_u^\gamma\le L_v.
--   $$
--
--   1. The lower limit $L_u$ of the spatial infimum of the population density is bounded below by the positive number $\delta_u$.
--   2. The lower limit $L_v$ of the spatial infimum of the signal concentration is bounded below by $\nu/\mu$ times the $\gamma$th power of $L_u$.
--
--   This conditional result gives a persistence bound for the density and a quantitative lower bound for the signal in terms of the density's asymptotic spatial infimum. Its scope is restricted to the two stated coefficient regimes and excludes the cases in which exactly one of $a$ and $b$ is zero.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.1, PDF p. 10.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMPart1Corrected.lean, lines 120-131, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_97.hex_39.Def_Chemotaxis_Paper3_IntervalDomainPersistencePart1StatementObstruction
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.Theorem_2_1_part1_corrected_intervalDomainM
    (p : CM2Params) :
    Theorem_2_1_part1_corrected intervalDomainM p := by sorry
