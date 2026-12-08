-- Prove2me | Theorems.hex_46.hex_78.Thm_Noba2018_Periodic_Bridges_killedClockShiftedScaleCenteredUniformLimit
-- name    : Noba2018.Periodic.Bridges.killedClockShiftedScaleCenteredUniformLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:57:40.292892+00:00
-- url     : https://prove2.me/theorems/467883ad-313a-5d1e-9a35-f77e8ede23a9
-- title:
--   KilledClockShiftedScaleCenteredUniformLimit
-- statement:
--   Use exact centered exponential-clock moments and a moving-endpoint bound for the high-rate limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_c3.hex_be.Thm_Noba2018_Periodic_Bridges_actualKilledCenteredMoment
import Theorems.hex_50.hex_31.Thm_Noba2018_Periodic_Bridges_clockChiSquareRationalLimit
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Theorems.hex_6f.hex_90.Thm_Noba2018_Periodic_Bridges_exponentialSquareTail
import Theorems.hex_bb.hex_c4.Thm_Noba2018_Periodic_Bridges_exponentialSquareModulus
import Theorems.hex_a2.hex_cb.Thm_Noba2018_Periodic_Bridges_uniformKilledTestExpectation
import Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
import Theorems.hex_1e.hex_a1.Thm_Noba2018_Periodic_Bridges_scaleExponentialGrowthFromLaplace
import Theorems.hex_84.hex_5a.Thm_Noba2018_Periodic_Bridges_shiftedScaleExponentialModulusBound
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedClockShiftedScaleCenteredUniformLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q x : ℝ) (hq : 0 < q) (hx : 0 < x) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    (∀ r > 0, ∀ y : ℝ, M r y univ ≤ 1) ∧
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc 0 x,
      |(∫ w, W (x+X w) ∂M r y)-W x*(M r y).real univ| < ε := by sorry
