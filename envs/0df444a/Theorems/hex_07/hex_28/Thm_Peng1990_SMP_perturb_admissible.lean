-- Prove2me | Theorems.hex_07.hex_28.Thm_Peng1990_SMP_perturb_admissible
-- name    : Peng1990.SMP.perturb_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:43.309056+00:00
-- url     : https://prove2.me/theorems/072877a6-c413-570a-a45e-dd474fcbb2a4
-- title:
--   Spike variations on progressive sets are admissible
-- statement:
--   Let $(\mathcal F^t)$ be a filtration on a probability space, and consider the control problem (1)-(2). If $u$ is admissible, $v_0\in U$, $D\subseteq[0,\infty)\times\Omega$ is a progressive set, $\tau\ge0$ and $\varepsilon\in\mathbb R$, then the spike variation
--   $$u^\varepsilon(s,\omega)=\begin{cases}v_0,&\tau\le s\le\tau+\varepsilon,\ (s,\omega)\in D,\\ u(s,\omega),&\text{otherwise}\end{cases}$$
--   is admissible. (With $D=[0,\infty)\times\Omega$ this is the spike variation of p. 968.)
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 968 (spike variation)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.perturb_admissible {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {cp : Peng1990.SMP.ControlProblem n k d} {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)}
  {v0 : Fin k → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hu : Peng1990.SMP.IsAdmissible cp 𝓕 P u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet 𝓕 D) (τ : ℝ≥0) (ε : ℝ) :
    IsAdmissible cp 𝓕 P (perturb u D τ ε v0) := by sorry
