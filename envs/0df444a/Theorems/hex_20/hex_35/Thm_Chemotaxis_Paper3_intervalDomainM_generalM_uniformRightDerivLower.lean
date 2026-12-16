-- Prove2me | Theorems.hex_20.hex_35.Thm_Chemotaxis_Paper3_intervalDomainM_generalM_uniformRightDerivLower
-- name    : Chemotaxis.Paper3.intervalDomainM_generalM_uniformRightDerivLower
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:22.248931+00:00
-- url     : https://prove2.me/theorems/20351b02-1517-5054-b84c-e56fe25dca47
-- title:
--   Uniform lower bound on forward difference quotients in time over the unit interval for a bounded positive global solution of the general-power chemotaxis system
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
--   A positive classical solution is called global if it is a positive classical solution on $(0,T)$ for every $T>0$. A global solution $(u,v)$ is called a positive global bounded solution if in addition $u(t,x)>0$ for all $t>0$ and $x\in(0,1)$, and there exists $M$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$.
--
--   Let $(u,v)$ be a positive global bounded solution. Then for every $t>0$ and every $\varepsilon>0$ there exists $\eta>0$ such that
--
--   $$
--   u_t(t,x)-\varepsilon\le\frac{u(t+h,x)-u(t,x)}{h}\qquad\text{for all } h\in(0,\eta)\text{ and all }x\in[0,1],
--   $$
--
--   where $u_t$ is the time derivative of $u$.
--
--   The number $\eta$ depends on $t$ and $\varepsilon$ but not on $x$. The estimate states that, uniformly over the compact interval $[0,1]$, forward difference quotients in time are bounded from below by the time derivative minus an arbitrarily small error. It is a uniform lower right-derivative property of the family $x\mapsto u(\cdot,x)$ at each positive time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMRegularity.lean, lines 14-93, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_74.hex_5f.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearCompactFamily
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_generalM_uniformRightDerivLower
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      UniformRightDerivLowerOnCompact (Set.Icc (0 : ℝ) 1)
        (intervalDomainActualLinearDanskinF u)
        (intervalDomainActualLinearDanskinFt u) t := by sorry
