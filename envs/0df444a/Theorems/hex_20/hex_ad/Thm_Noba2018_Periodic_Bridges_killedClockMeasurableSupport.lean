-- Prove2me | Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
-- name    : Noba2018.Periodic.Bridges.killedClockMeasurableSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:43:43.275978+00:00
-- url     : https://prove2.me/theorems/20adb243-42b7-5252-8adf-c05c97b1e9d2
-- title:
--   Killed Clock Measurable Support
-- statement:
--   Control the actual killed reserve law at exponential waiting times.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedClockMeasurableSupport {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    Measurable X ∧ (∀ y, Measurable (τ y)) ∧
      ∀ r y : ℝ, 0 ≤ y → ∀ᵐ w ∂M r y, -y ≤ X w := by sorry
