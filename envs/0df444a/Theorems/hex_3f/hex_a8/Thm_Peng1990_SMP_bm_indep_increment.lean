-- Prove2me | Theorems.hex_3f.hex_a8.Thm_Peng1990_SMP_bm_indep_increment
-- name    : Peng1990.SMP.bm_indep_increment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:24:38.756465+00:00
-- url     : https://prove2.me/theorems/3fa81582-4234-5396-851b-6abc52bfdaa1
-- title:
--   Brownian increments are independent of the natural filtration
-- statement:
--   Let $B=(B^1,\dots,B^d)$ be a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ (independent real Brownian coordinates), and let $\mathcal F^s=\sigma\{B(r):0\le r\le s\}$ be its natural, uncompleted filtration. For $0\le s\le t$ the increment $B(t)-B(s)\in\mathbb R^d$ is independent of $\mathcal F^s$:
--
--   $$\sigma\big(B(t)-B(s)\big)\ \perp\!\!\!\perp\ \mathcal F^s .$$
--
--   This is the basic Markov property behind the Itô isometry and the martingale property of stochastic integrals against $B$.
-- source:
--   Peng 1990 (SIAM J. Control Optim. 28(4), https://doi.org/10.1137/0328054), p. 967, setting: standard d-dimensional Wiener process with natural filtration; standard fact (Karatzas-Shreve, Brownian Motion and Stochastic Calculus, Thm 2.9.1 / Markov property)

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

theorem Peng1990.SMP.bm_indep_increment {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : Peng1990.SMP.IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (Peng1990.SMP.brownianFiltration hB s)
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P := by sorry
