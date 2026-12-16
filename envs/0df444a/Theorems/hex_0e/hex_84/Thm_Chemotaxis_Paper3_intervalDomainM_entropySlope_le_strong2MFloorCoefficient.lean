-- Prove2me | Theorems.hex_0e.hex_84.Thm_Chemotaxis_Paper3_intervalDomainM_entropySlope_le_strong2MFloorCoefficient
-- name    : Chemotaxis.Paper3.intervalDomainM_entropySlope_le_strong2MFloorCoefficient
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:56.212482+00:00
-- url     : https://prove2.me/theorems/0e843d82-9873-5821-aced-de79fdc0448f
-- title:
--   Conditional entropy dissipation inequality with a signal floor for a chemotaxis system with exponent $m\ge 1$ on the unit interval
-- statement:
--   Let $m,\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--
--   Let $T>0$. A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold. (a) $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$. (b) For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$. (c) The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$. (d) For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Define the constant
--   $$
--   C_{\alpha,\gamma}=\begin{cases}\dfrac{(\alpha+1)^2}{4\alpha}, & \alpha<1,\\[2mm] 1, & \alpha\ge 1,\ \gamma\le 1,\\[1mm] \dfrac{\gamma^{2}}{2\gamma-1}, & \alpha\ge 1,\ \gamma>1 .\end{cases}
--   $$
--   For $u_*>0$ and $\varphi\ge 0$ define the coefficient
--   $$
--   \Lambda(u_*,\varphi)=b-\frac{\chi_0^{2}\,\nu^{2}\,(2m-1)\,C_{\alpha,\gamma}u_*^{\,2\gamma-\alpha+2m-2}}{16\,\mu\,(1+\varphi)^{2\beta}} .
--   $$
--
--   Assume the following.
--
--   1. $m\ge 1$ and $2\gamma\le\alpha+1$.
--
--   2. $(u,v)$ is a positive classical solution on $(0,T)$.
--
--   3. $(u_*,v_*)$ is a positive spatially homogeneous steady state, that is, $u_*>0$, $v_*\ge 0$, $u_*\,(a-b\,u_*^{\alpha})=0$ and $\mu v_*=\nu u_*^{\gamma}$.
--
--   4. $t\in(0,T)$ is a time and $\varphi\ge 0$ is a constant with $v(t,x)\ge\varphi$ for every $x\in[0,1]$.
--
--   Then
--   $$
--   \int_0^1\Bigl(1-\Bigl(\frac{u_*}{u(t,x)}\Bigr)^{2m-1}\Bigr)\,u_t(t,x)\,dx\le-\Lambda(u_*,\varphi)\int_0^1\bigl(u(t,x)-u_*\bigr)\bigl(u(t,x)^{\alpha}-u_*^{\alpha}\bigr)\,dx .
--   $$
--
--   The result is conditional on the lower bound $\varphi$ for the signal at the time $t$. The integrand $1-(u_*/u)^{2m-1}$ is the derivative of the entropy density $\int_{u_*}^{u}\bigl(1-(u_*/\tau)^{2m-1}\bigr)\,d\tau$, so the left side is the entropy density derivative integrated against $u_t$. The result bounds this quantity by a multiple of the dissipation integral on the right, whose integrand is nonnegative. The coefficient $\Lambda(u_*,\varphi)$ depends on the signal floor $\varphi$ and makes the right side nonpositive whenever $\Lambda(u_*,\varphi)\ge 0$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyStrong2Global.lean, lines 223-323, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_b5.hex_39.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrong2Global
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_entropySlope_le_strong2MFloorCoefficient
    {p : CM2Params} {T t uStar vStar floor : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1)
    (hfloor : 0 ≤ floor)
    (hVfloor : ∀ x : intervalDomainPoint, floor ≤ v t x) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
      -strong2MFloorCoefficient p uStar floor *
        chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by sorry
