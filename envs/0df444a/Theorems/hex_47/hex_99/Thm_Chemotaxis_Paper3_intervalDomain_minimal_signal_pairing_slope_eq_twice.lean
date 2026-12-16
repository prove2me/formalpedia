-- Prove2me | Theorems.hex_47.hex_99.Thm_Chemotaxis_Paper3_intervalDomain_minimal_signal_pairing_slope_eq_twice
-- name    : Chemotaxis.Paper3.intervalDomain_minimal_signal_pairing_slope_eq_twice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:55.163255+00:00
-- url     : https://prove2.me/theorems/4799a94b-a6be-5ec6-bf85-9d29de0a2c1b
-- title:
--   Conditional time-derivative pairing identity on the unit interval
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical parabolic–elliptic chemotaxis solution on the closed interval $[0,1]$. For every time $s\in(0,T)$ and every spatial point $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge 0$. In the interior $0<x<1$, the time derivative of $u$ equals the sum of diffusion $\partial_{xx}u$, the chemotactic term $-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_xv\bigr)$, and the reaction $u(a-bu^\alpha)$. The signal equation is $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Both fields have zero normal derivative at $x=0$ and $x=1$ for every $s\in(0,T)$. Here $\partial_x$ and $\partial_{xx}$ denote the first and second spatial derivatives. The model parameters include a positive integer $N$, positive real exponents $\alpha$, $\gamma$, and $m$ for the reaction, signal production, and population factor in the chemotactic flux, respectively, and a nonnegative real exponent $\beta$ for signal attenuation in the flux. The signal decay and production coefficients $\mu$ and $\nu$ are positive. The reaction coefficients $a$ and $b$ are nonnegative, and the chemotactic coefficient $\chi_0$ is real with no sign restriction. The identity is conditional on $\gamma=1$ and on the choice of a spatially constant equilibrium $(u_*,v_*)$ with $u_*>0$, $v_*\ge 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. For every $t\in(0,T)$, with $\partial_t$ denoting differentiation in time at fixed $x$ and $dx$ denoting spatial integration, one has
--   $$
--   \int_0^1 \partial_t\bigl([u(t,x)-u_*][v(t,x)-v_*]\bigr)\,dx=2\int_0^1 \partial_tu(t,x)[v(t,x)-v_*] \;dx.
--   $$
--
--   The identity replaces the spatial integral of the pointwise time derivative of the product of the two equilibrium deviations by twice the spatial pairing of the population time derivative with the signal deviation.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalEnergy.lean, lines 640-780, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_0b.hex_4d.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalEnergy
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomain_minimal_signal_pairing_slope_eq_twice
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
      intervalDomainMinimalSignalPairingTimeIntegrand
        u v uStar vStar t y) =
      2 * (∫ y in (0 : ℝ)..1,
        deriv (fun r => intervalDomainLift (u r) y) t *
          (intervalDomainLift (v t) y - vStar)) := by sorry
