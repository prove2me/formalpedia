-- Prove2me | Theorems.hex_12.hex_a6.Thm_Chemotaxis_Paper3_intervalDomainM_eventualC1_of_lateSupClose
-- name    : Chemotaxis.Paper3.intervalDomainM_eventualC1_of_lateSupClose
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:57.349566+00:00
-- url     : https://prove2.me/theorems/12a67c91-56b0-5ffc-a7ba-1208b0086ef6
-- title:
--   Conditional eventual exponential $C^1$ convergence to a linearly stable constant equilibrium from late sup-norm closeness, on the unit interval
-- statement:
--   Let $\alpha,\gamma,m,\mu,\nu>0$, $b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters and let $a>0$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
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
--   Let $u_*>0$ and $v_*\ge 0$ be constants forming a spatially homogeneous equilibrium, that is, $u_*(a-b\,u_*^{\alpha})=0$ and $\mu v_*=\nu u_*^{\gamma}$. For $\lambda\ge 0$ put
--
--   $$
--   \sigma(\lambda)=-\lambda+\frac{\chi_0\,\nu\,\gamma\,u_*^{\,m+\gamma-1}\,\lambda}{(1+v_*)^{\beta}\,(\mu+\lambda)}-a\,\alpha .
--   $$
--
--   The equilibrium is called linearly stable if $\sigma(n^{2}\pi^{2})<0$ for every integer $n\ge 1$, where $n^{2}\pi^{2}$ are the nonzero Neumann eigenvalues of $-\partial_{xx}$ on $[0,1]$.
--
--   For functions $f,g$ on $[0,1]$ put $d_{C^1}(f,g)=\sup_{x\in[0,1]}|f(x)-g(x)|+\sup_{x\in(0,1)}|f'(x)-g'(x)|$. Let $(u,v)$ be a positive global bounded solution and assume that for every $\varepsilon>0$ there is a time $t\ge 1$ with
--
--   $$
--   \sup_{x\in[0,1]}|u(t,x)-u_*|<\varepsilon .
--   $$
--
--   Then there exist constants $C>0$, $\rho>0$ and $t_0>0$ such that
--
--   $$
--   d_{C^1}\bigl(u(t,\cdot),u_*\bigr)+d_{C^1}\bigl(v(t,\cdot),v_*\bigr)\le C\,e^{-\rho t}\qquad\text{for all }t\ge t_0 .
--   $$
--
--   The result is a conditional stabilization statement at a linearly stable constant equilibrium. The assumption that the density comes arbitrarily close to $u_*$ in the supremum norm at some times $t\ge 1$ is upgraded to exponential convergence of both components to $(u_*,v_*)$ in the $C^1$ distance $d_{C^1}$ for all sufficiently large times. The constants $C$, $\rho$ and $t_0$ may depend on the solution.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyStrong1Global.lean, lines 44-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_eventualC1_of_lateSupClose
    (p : CM2Params)
    {uStar vStar : ℝ}
    (ha : 0 < p.a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hlate : ∀ eps : ℝ, 0 < eps → ∃ t, 1 ≤ t ∧
      SupCloseToConstant intervalDomainM (u t) uStar eps) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomainM intervalDomainMSectorialStabilityNorms
          u v uStar vStar C rate t₀ := by sorry
