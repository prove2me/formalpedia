-- Prove2me | Theorems.hex_21.hex_24.Thm_Peng1990_SMP_state_exists
-- name    : Peng1990.SMP.state_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:26.061148+00:00
-- url     : https://prove2.me/theorems/21249b1c-cf1b-4d8a-8894-700c344281d8
-- title:
--   Every admissible control has a trajectory
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. Let $(g,\sigma,l,h)$ be the data of the control problem (1)-(2) satisfying Assumption (3), with control domain $U$ and horizon $T$, driven by $B$ with filtration $(\mathcal F^t)$. For every admissible control $w$ (progressive, $U$-valued, $\sup_{t\le T}E|w(t)|^m<\infty$ for all $m\ge1$) the state equation $dx=g(x,w)\,dt+\sum_j\sigma^j(x,w)\,dB^j$, $x(0)=x_0$, has a solution on $[0,T]$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 967, eq. (1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.state_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d}
  (hB : Peng1990.SMP.IsStdBrownian P B) (h3 : Peng1990.SMP.Assumption3 cp) {w : ℝ≥0 → Ω → Fin k → ℝ}
  (hw : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P w) :
    ∃ x, SolvesState cp (brownianFiltration hB) P B w x := by sorry
