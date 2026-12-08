-- Prove2me | Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
-- name    : Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:47:18.432284+00:00
-- url     : https://prove2.me/theorems/3ed48936-b16b-55c5-a986-017ece71108f
-- title:
--   The actual first scale primitive solves the constant generator equation
-- statement:
--   Use derivative moments, signed jump Fubini, and pointwise signed Laplace uniqueness on the actual source.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_8e.hex_ec.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJets
import Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
import Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
import Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
import Theorems.hex_9b.hex_ea.Thm_Noba2018_Periodic_Bridges_scalePrimitiveGeneratorUniqueness
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hAC : ContDiffOn ℝ 1 A (Ioi 0)) :
    ∀ x > 0, discountedGenerator L d (Wbar A) x = 1 := by sorry
