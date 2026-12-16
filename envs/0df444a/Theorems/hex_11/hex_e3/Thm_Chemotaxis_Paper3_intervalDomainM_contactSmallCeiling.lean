-- Prove2me | Theorems.hex_11.hex_e3.Thm_Chemotaxis_Paper3_intervalDomainM_contactSmallCeiling
-- name    : Chemotaxis.Paper3.intervalDomainM_contactSmallCeiling
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:17.192216+00:00
-- url     : https://prove2.me/theorems/11e3e9c7-2250-54d2-85ba-7d09190fe63a
-- title:
--   Small spatial minima force uniformly small population profiles at late times
-- statement:
--   Consider a global classical population and signal pair $(u,v)$ on the unit interval with homogeneous Neumann boundary conditions for both fields at $x=0$ and $x=1$. The population equation is $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$, and the signal equation is $0=v_{xx}-\mu v+\nu u^\gamma$. Assume $m\ge1$ for the chemotactic flux exponent. The sensitivity $\chi_0$ is real, $\beta\ge0$ is the signal saturation exponent, $a\ge0$ is the growth coefficient, $b\ge0$ is the damping coefficient, and $\alpha>0$ is the damping exponent. The signal decay and production coefficients are $\mu>0$ and $\nu>0$, and the production exponent is $\gamma>0$. Assume that $u$ is bounded globally in time and space and is pointwise positive for every positive time in the open interval. No uniform positive lower bound is assumed.
--
--   Let $m_u(t)=\min_{x\in[0,1]}u(t,x)$ be the spatial minimum at time $t$, and let $\widetilde u(t,y)$ be the spatial profile extended by zero outside $[0,1]$. Then
--   $$
--   \forall\varepsilon>0\quad\exists T>0\quad\exists\delta>0\quad\forall t\ge T\quad\bigl(m_u(t)\le\delta\ \Longrightarrow\ \forall y\in\mathbb R\ \lvert\widetilde u(t,y)\rvert\le\varepsilon\bigr).
--   $$
--   Here $\varepsilon$ is the prescribed uniform ceiling, $T$ is the starting time, $\delta$ is the threshold for the spatial minimum, and $y$ is the spatial coordinate of the extended profile. The time $T$ and threshold $\delta$ may depend on the solution and the ceiling but not on the time $t$ at which the implication is applied.
--
--   The result turns a small minimum at a sufficiently late time into a uniform bound for that same population profile. It does not assert that the minimum ever reaches the threshold.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMContactSmallCeilingConstruction.lean, lines 31-195, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b0.hex_97.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMPositiveLogisticPart1
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_contactSmallCeiling
    (p : CM2Params) (hm : 1 ≤ p.m)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IntervalDomainMContactSmallCeiling u := by sorry
