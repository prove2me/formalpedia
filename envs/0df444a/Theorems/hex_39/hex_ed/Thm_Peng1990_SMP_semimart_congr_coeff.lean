-- Prove2me | Theorems.hex_39.hex_ed.Thm_Peng1990_SMP_semimart_congr_coeff
-- name    : Peng1990.SMP.semimart_congr_coeff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:13.571533+00:00
-- url     : https://prove2.me/theorems/39ed6cff-b16d-4c61-b54a-0fe97a0c4138
-- title:
--   Changing the data of an Itô semimartingale on null sets
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). If $X$ is an Itô semimartingale with data $(X_0,a,\gamma)$, and $X_0'=X_0$ a.s., while $a',\gamma'_j\in L^2_{\mathcal F}$ agree with $a,\gamma_j$ $ds\otimes dP$-a.e. on $[0,T]\times\Omega$, then $X$ is an Itô semimartingale with data $(X_0',a',\gamma')$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. bookkeeping

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_congr_coeff {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
  {γ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ) {X0' : Ω → ℝ} {a' : ℝ≥0 → Ω → ℝ}
  {γ' : Fin d → ℝ≥0 → Ω → ℝ} (h0 : X0 =ᵐ[P] X0') (ha' : Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T a')
  (hγ' : ∀ (j : Fin d), Peng1990.SMP.L2F (Peng1990.SMP.brownianFiltration hB) P T (γ' j))
  (ha : ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, a q.1.toNNReal q.2 = a' q.1.toNNReal q.2)
  (hγ :
    ∀ (j : Fin d), ∀ᵐ (q : ℝ × Ω) ∂((volume : Measure ℝ).restrict (Set.Icc 0 ↑T)).prod P, γ j q.1.toNNReal q.2 = γ' j q.1.toNNReal q.2) :
    IsSemimart (brownianFiltration hB) P T B X X0' a' γ' := by sorry
