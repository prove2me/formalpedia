-- Prove2me | Theorems.hex_42.hex_0b.Thm_Chemotaxis_Paper1_positiveStationary_eq_one_of_uniformlyPositive
-- name    : Chemotaxis.Paper1.positiveStationary_eq_one_of_uniformlyPositive
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:18.562096+00:00
-- url     : https://prove2.me/theorems/420ba5fd-53ac-53c0-a6e1-8a98c7f23184
-- title:
--   Conditional rigidity of uniformly positive stationary profiles
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively. Let $\chi$ be the real chemotactic sensitivity and $c\in\mathbb R$ the wave speed. The conclusion is conditional on $\alpha=m+\gamma-1$, $0\le\chi<\tfrac12$, and the following profile assumptions. Let $M,d>0$ be real constants and let $U\colon\mathbb R\to\mathbb R$ be continuous, bounded, and twice continuously differentiable. For every $x\in\mathbb R$, assume $0\le U(x)$, $U(x)\le M$, and $d\le U(x)$. Let $V(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}U(y)^\gamma\,dy$ be the unit-coefficient elliptic response, where $y$ is the integration variable. Assume that $U''(x)+cU'(x)-\chi(U^mV')'(x)+U(x)(1-U(x)^\alpha)=0$ for every $x\in\mathbb R$, with primes denoting spatial derivatives. Then
--   $$
--   U(x)=1\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   This rigidity result identifies the constant unit state as the only stationary profile satisfying the stated global bounds, regularity, and parameter restrictions.
-- source:
--   Chemotaxis/Paper1/WavePositiveStationaryLiouville.lean, lines 156-537, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Set Topology Real
open Chemotaxis

theorem Chemotaxis.Paper1.positiveStationary_eq_one_of_uniformlyPositive
    (p : CMParams) {c M d : ℝ} {U : ℝ → ℝ}
    (hα : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hM : 0 < M) (hd : 0 < d)
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x)
    (hUM : ∀ x, U x ≤ M) (hlower : ∀ x, d ≤ U x)
    (hU2 : ContDiff ℝ 2 U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    U = fun _ => (1 : ℝ) := by sorry
