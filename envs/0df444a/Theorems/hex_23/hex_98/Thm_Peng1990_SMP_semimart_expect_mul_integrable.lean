-- Prove2me | Theorems.hex_23.hex_98.Thm_Peng1990_SMP_semimart_expect_mul_integrable
-- name    : Peng1990.SMP.semimart_expect_mul_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:25.243973+00:00
-- url     : https://prove2.me/theorems/2398f594-62aa-53c4-871b-281ca4d8cb42
-- title:
--   Integrability in the expected product rule
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). For Itô semimartingales $X,Y$ with data $(X_0,a,\gamma)$, $(Y_0,b,\delta)$ and $t\le T$, the process $Xb+aY+\sum_j\gamma_j\delta_j$ is integrable on $[0,t]\times\Omega$ for $ds\otimes dP$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. duality relations (13), (17)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_expect_mul_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ} {X0 Y0 : Ω → ℝ} {a b : ℝ≥0 → Ω → ℝ}
  {γ δ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ)
  (hY : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B Y Y0 b δ) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun q : ℝ × Ω => X q.1.toNNReal q.2 * b q.1.toNNReal q.2
        + a q.1.toNNReal q.2 * Y q.1.toNNReal q.2
        + ∑ j, γ j q.1.toNNReal q.2 * δ j q.1.toNNReal q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) t)).prod P) := by sorry
