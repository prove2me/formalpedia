-- Prove2me | Theorems.hex_46.hex_64.Thm_Noba2018_Periodic_Bridges_killedClockIncrementUniformLimit
-- name    : Noba2018.Periodic.Bridges.killedClockIncrementUniformLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:54:03.39348+00:00
-- url     : https://prove2.me/theorems/46642526-8afc-5838-9a5d-fff881cbcd89
-- title:
--   Killed Clock Increment Uniform Limit
-- statement:
--   Control the actual killed reserve law at exponential waiting times.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_20.hex_ad.Thm_Noba2018_Periodic_Bridges_killedClockMeasurableSupport
import Theorems.hex_c3.hex_be.Thm_Noba2018_Periodic_Bridges_actualKilledCenteredMoment
import Theorems.hex_50.hex_31.Thm_Noba2018_Periodic_Bridges_clockChiSquareRationalLimit
import Theorems.hex_11.hex_db.Thm_Noba2018_Periodic_Bridges_killedMassRectangle
import Theorems.hex_6f.hex_90.Thm_Noba2018_Periodic_Bridges_exponentialSquareTail
import Theorems.hex_bb.hex_c4.Thm_Noba2018_Periodic_Bridges_exponentialSquareModulus
import Theorems.hex_a2.hex_cb.Thm_Noba2018_Periodic_Bridges_uniformKilledTestExpectation
import Theorems.hex_46.hex_6e.Thm_Noba2018_Periodic_Bridges_linearExponentialEnvelope
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedClockIncrementUniformLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ y ∈ Icc 0 b, Integrable X (M r y) ∧ |∫ w, X w ∂M r y| < ε := by sorry
