-- Prove2me | Theorems.hex_04.hex_95.Thm_Chemotaxis_Paper3_FiniteWeightedQuadraticDuhamelData_exponential_bound
-- name    : Chemotaxis.Paper3.FiniteWeightedQuadraticDuhamelData.exponential_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:37.579082+00:00
-- url     : https://prove2.me/theorems/0495c499-b8ed-5f97-9bea-dac0fdbb4a84
-- title:
--   Conditional exponential bound on an open finite time horizon
-- statement:
--   Let $T>0$ be the finite time horizon and let $S\colon\mathbb R\to\mathbb R$ be a scalar size function that is nonnegative and continuous on $[0,T)$. Let $0<\theta<1$ be the kernel singularity exponent, $\sigma$ the smoothing rate, $\delta$ the linear decay rate, and $r$ the target decay rate, with $0<r<\sigma$ and $r\le\delta$. Let $A,B\ge0$ be the linear and quadratic estimate constants, respectively, and let $d\ge0$ be the initial datum size. Let $R>0$ be the target radius and $P>0$ the radius within which the integral estimate is available, with $R\le P$. Assume $S(0)\le Ad$ and $Ad\le R/2$.
--
--   For each $t\in[0,T)$, assume that the function of the integration time $s$ given by $(t-s)^{-\theta}e^{-\sigma(t-s)}S(s)^2$ is Lebesgue integrable over the interval from $0$ to $t$. Assume further that for each such $t$, if $S(s)\le P$ for every $s\in[0,t]$, then
--
--   $$
--   S(t)\le A e^{-\delta t}d+B\int_0^t(t-s)^{-\theta}e^{-\sigma(t-s)}S(s)^2\,ds.
--   $$
--
--   Write $\mathcal M(\theta,\sigma-r)$ for the supplied reserved mass of the singular kernel at exponent $\theta$ and rate gap $\sigma-r$. Assume $BR^2\mathcal M(\theta,\sigma-r)\le R/4$. Conditional on these hypotheses, the bound holds for every $t$ with $0\le t<T$.
--
--   $$
--   S(t)\le R e^{-rt}.
--   $$
--
--   This estimate turns local control by a quadratic integral inequality into decay at the prescribed rate throughout the open finite horizon. It does not assert a bound at $t=T$.
-- source:
--   Chemotaxis/Paper3/FiniteWeightedDuhamelStability.lean, lines 127-334, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_67.hex_82.Def_Chemotaxis_Paper3_FiniteWeightedDuhamelStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real

theorem Chemotaxis.Paper3.FiniteWeightedQuadraticDuhamelData.exponential_bound
    {size : ℝ → ℝ} (H : FiniteWeightedQuadraticDuhamelData size) :
    ∀ t, 0 ≤ t → t < H.horizon →
      size t ≤ H.radius * Real.exp (-H.rate * t) := by sorry
