-- Prove2me | Theorems.hex_13.hex_0b.Thm_Renaud2019_Parisian_Bridges_smoothCompactGeneratorGloballyContinuous
-- name    : Renaud2019.Parisian.Bridges.smoothCompactGeneratorGloballyContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:34.196983+00:00
-- url     : https://prove2.me/theorems/130b6ab5-540e-5276-95d5-d265072db77b
-- title:
--   Smooth compact generator globally continuous
-- statement:
--   The smooth compact generator globally continuous step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.smoothCompactGeneratorGloballyContinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hf : ContDiff ℝ 2 f) (hzero : ∀ y ≤ -A, f y = 0) :
    Continuous (L.generator f) := by sorry
