-- Prove2me | Theorems.hex_37.hex_46.Thm_Chemotaxis_Paper3_intervalDomainM_spatialMin_slope_isBoundedUnder
-- name    : Chemotaxis.Paper3.intervalDomainM_spatialMin_slope_isBoundedUnder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:14.169456+00:00
-- url     : https://prove2.me/theorems/374644a6-9e02-5c80-b5a4-053c26521076
-- title:
--   Lower boundedness of forward difference quotients of the spatial minimum of the density for positive global bounded solutions on the unit interval
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. For $T>0$ a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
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
--   A pair $(u,v)$ is a positive global bounded solution if it is a positive classical solution on $(0,T)$ for every $T>0$ and if there are $M\in\mathbb R$ and $t_M>0$ such that $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all $t\ge t_M$.
--
--   For such a solution let $\underline u(t)=\inf_{x\in[0,1]}u(t,x)$ denote the spatial minimum of the density. Then for every $t>0$ there are a real number $c$ and $\delta>0$ such that
--
--   $$
--   \frac{\underline u(t+h)-\underline u(t)}{h}\ge c\qquad\text{for all }h\in(0,\delta).
--   $$
--
--   The constants $c$ and $\delta$ may depend on the solution and on $t$.
--
--   The result is a one-sided regularity statement for the spatial minimum $\underline u$ of a positive global bounded solution. At every time $t>0$ the forward difference quotients of $\underline u$ are bounded from below for small $h>0$, which is the kind of input that a comparison argument for $\underline u$ based on right Dini derivatives requires.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMSlopeBounds.lean, lines 18-92, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_spatialMin_slope_isBoundedUnder
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      IsBoundedUnder GE.ge (𝓝[>] (0 : ℝ))
        (fun h : ℝ =>
          (intervalDomainSpatialMin u (t + h) -
              intervalDomainSpatialMin u t) / h) := by sorry
