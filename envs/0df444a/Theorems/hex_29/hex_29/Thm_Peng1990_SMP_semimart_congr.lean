-- Prove2me | Theorems.hex_29.hex_29.Thm_Peng1990_SMP_semimart_congr
-- name    : Peng1990.SMP.semimart_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:25.489348+00:00
-- url     : https://prove2.me/theorems/292961e9-5883-53f9-8743-0d714ac81d9c
-- title:
--   Itô semimartingales are stable under modification
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). If $X$ is an Itô semimartingale with data $(X_0,a,\gamma)$ and $X'$ is progressive with $X'(t)=X(t)$ a.s. for every $t\le T$, then $X'$ is an Itô semimartingale with the same data.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. bookkeeping

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_congr {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
  {γ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ) {X' : ℝ≥0 → Ω → ℝ}
  (hX' : IsStronglyProgressive (Peng1990.SMP.brownianFiltration hB) X') (h : ∀ t ≤ T, X t =ᵐ[P] X' t) :
    IsSemimart (brownianFiltration hB) P T B X' X0 a γ := by sorry
