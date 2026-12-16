-- Prove2me | Theorems.hex_3d.hex_16.Thm_Chemotaxis_Paper3_intervalDomain_solution_signal_lower_of_mass_upper
-- name    : Chemotaxis.Paper3.intervalDomain_solution_signal_lower_of_mass_upper
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:05.767071+00:00
-- url     : https://prove2.me/theorems/3d1634aa-8394-5965-81cb-c402ee140c05
-- title:
--   Conditional pointwise lower bound for the signal from mass and a density ceiling
-- statement:
--   Let $I=[0,1]$ and let $(u,v)$ be a classical parabolic–elliptic chemotaxis solution on $I$ with time horizon $T>0$. The population density $u$ is strictly positive and the signal concentration $v$ is nonnegative on the closed interval at every time in $(0,T)$. For $0<s<T$ and $0<x<1$ the equations are $u_s=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote derivatives and $J$ is the model chemotactic flux. Both normal derivatives vanish at $x=0$ and $x=1$. Write $\mathcal P$ for the model parameters. They include a positive integer $N$, the positive exponents $\alpha,\gamma,m$ for logistic damping, signal production and the density dependence of chemotaxis, the signal removal and production coefficients $\mu,\nu>0$, the chemotactic coefficient $\chi_0$ with no sign restriction, the growth and damping coefficients $a,b\ge0$, and the signal sensitivity exponent $\beta\ge0$.
--
--   The estimate is conditional on the mass and density ceiling at a fixed time $t\in(0,T)$. Let $u_*$ be the mass $\int_0^1u(t,z)\,dz$ and suppose that $M>0$ satisfies $u(t,z)\le M$ for every $z\in I$. Denote the unit-interval Neumann resolvent constant for the mass estimate by $K_{\mathcal P}$ and the lower bound for the integral of $u(t,\cdot)^\gamma$ determined by these data by $L_{\mathcal P}(u_*,M)$. Then
--
--   $$
--   v(t,x)\ge K_{\mathcal P}\,\nu\,L_{\mathcal P}(u_*,M)\qquad\text{for every }x\in I.
--   $$
--
--   The estimate converts a mass identity and a pointwise density ceiling at one time into a spatially uniform lower bound for the signal at that same time, including at both endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalFloor.lean, lines 107-229, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomain_solution_signal_lower_of_mass_upper
    (p : CM2Params) {T t uStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hM : 0 < M)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p uStar M ≤ intervalDomainLift (v t) x := by sorry
