-- Prove2me | Theorems.hex_03.hex_33.Thm_Chemotaxis_Paper3_exists_minimal_critical_lp_damping_constant
-- name    : Chemotaxis.Paper3.exists_minimal_critical_lp_damping_constant
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:09.475202+00:00
-- url     : https://prove2.me/theorems/03338827-83b0-51e5-8cc4-d86838cf2643
-- title:
--   Conditional $L^P$ damping at $m=1$ under a strict sensitivity bound
-- statement:
--   Let $u(t,x)$ denote the population density and $v(t,x)$ the chemical concentration at time $t$ and position $x\in[0,1]$. Let $N$ be the positive integer dimension parameter of the model, with the spatial domain here fixed to the unit interval. The parabolic–elliptic system has unit diffusion coefficients and chemotactic flux $\chi_0 u(1+v)^{-\beta}\partial_x v$, whose divergence enters the population equation with a minus sign. Thus the flux exponent is $m=1$. The reaction term is $u(a-bu^\alpha)$, where the reaction exponent satisfies $\alpha>0$ and the growth and damping coefficients satisfy $a=b=0$. The elliptic chemical equation has decay term $-\mu v$ and production term $\nu u^\gamma$, with $\mu,\nu,\gamma>0$. Both fields have zero normal derivative at $x=0$ and $x=1$.
--
--   Fix a real energy exponent $P>1$ and a prescribed equilibrium density $u_*>0$. Assume that the sensitivity decay exponent satisfies $\beta\ge1$ and that the sensitivity amplitude satisfies $0<\chi_0<(2\beta-1)/P$. The estimate is conditional on $(u,v)$ being a global classical solution with $u$ uniformly bounded and $u(t,x)>0$ for every $t>0$ and $x\in(0,1)$, and on $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$. The mass equals the equilibrium density because the interval has length one. Define $E_P(t)=\int_0^1 |u(t,x)|^P\,dx$, where $dx$ denotes spatial integration. There exists a real constant $K\ge0$, chosen before the solution, such that for every pair satisfying these conditions and every $t>0$,
--   $$\frac{1}{P}\frac{d}{dt}E_P(t)+E_P(t)\le K.$$
--
--   The estimate gives a solution-independent upper bound on the scaled energy derivative plus the energy at $m=1$, for the prescribed mass and under the strict sensitivity restriction tied to $P$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalEventualLp.lean, lines 30-213, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.exists_minimal_critical_lp_damping_constant
    (p : CM2Params) {pExp uStar : ℝ}
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hbeta : 1 ≤ p.β) (hchi : 0 < p.χ₀)
    (hp : 1 < pExp)
    (hupper : p.χ₀ < (2 * p.β - 1) / pExp)
    (huStar : 0 < uStar) :
    ∃ K, 0 ≤ K ∧
      ∀ (u v : ℝ → intervalDomainPoint → ℝ),
        PositiveGlobalBoundedSolution intervalDomain p u v →
        HasEquilibriumMassOnPositiveTimes intervalDomain u uStar →
        ∀ t, 0 < t →
          (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
            intervalDomainLpEnergy pExp u t ≤ K := by sorry
