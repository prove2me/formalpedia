-- Prove2me | Theorems.hex_31.hex_50.Thm_Noba2018_Periodic_Bridges_secondScalePrimitiveNoStanding
-- name    : Noba2018.Periodic.Bridges.secondScalePrimitiveNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:48:07.669601+00:00
-- url     : https://prove2.me/theorems/315013fd-fdd3-52aa-a8aa-9f9d294e5009
-- title:
--   The second scale primitive has linear generator forcing without finite mean
-- statement:
--   Repeat the fixed-sign weighted calculation on the first primitive and identify the linear forcing by signed Laplace uniqueness.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
import Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
import Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.secondScalePrimitiveNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A) :
    ∀ x > 0, discountedGenerator L d (Wdouble A) x = x := by sorry
