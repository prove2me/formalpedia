-- Prove2me | Theorems.hex_44.hex_3c.Thm_KLP2012_Bridges_smoothRateHJBRightAverage
-- name    : KLP2012.Bridges.smoothRateHJBRightAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:22.012162+00:00
-- url     : https://prove2.me/theorems/443c929e-c4cc-59f5-a5b6-5d48dc1cc648
-- title:
--   A smooth one-sided average preserves the joint rate HJB
-- statement:
--   Average the exact killed payoff over compact positive shifts. The generator and derivative commute with the average, so the HJB holds separately for every fixed allowed rate.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem KLP2012.Bridges.smoothRateHJBRightAverage (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (q δ ε M : ℝ)
    (he : 0<ε) (hf : ∀ t,0≤f t ∧ f t≤M)
    (hfz : ∀ t<0,f t=0) (hfC : ContinuousOn f (Ici 0))
    (hfS : KLP2012.SufficientlySmooth X f)
    (hH : KLP2012.generatorHJB X q δ f) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℝ), IsProbabilityMeasure μ ∧
       (∀ᵐ s ∂μ, s∈Icc ε (2*ε)) ∧ (∀ t,g t=∫ s,f (t+s) ∂μ) ∧
       ContDiff ℝ 2 g ∧ (∀ t,0≤g t ∧ g t≤M) ∧ (∀ t≤-(3*ε),g t=0) ∧
       (∀ t≥0, ∀ r∈Icc 0 δ,discountedGenerator X q g t-r*deriv g t+r≤0)  := by sorry
