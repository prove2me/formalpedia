-- Prove2me | Theorems.hex_48.hex_bf.Thm_Noba2018_Periodic_Bridges_finiteActivityVolterraNoStanding
-- name    : Noba2018.Periodic.Bridges.finiteActivityVolterraNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:27:18.01943+00:00
-- url     : https://prove2.me/theorems/48bf309b-68cb-5fdb-8bdc-aefc048509ef
-- title:
--   Actual finite-activity scale renewal relation
-- statement:
--   Recover pointwise equality on positive reserves by signed Laplace uniqueness and continuity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b7.hex_e4.Thm_Noba2018_Periodic_Bridges_finiteActivityVolterraLaplaceNoStanding
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_c5.hex_cc.Thm_AvramDividend_Classical_scaleFunction_jump_convolution_weighted_integrable_finite_activity
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic intervalIntegral
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.finiteActivityVolterraNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    (∀ x > 0, IntervalIntegrable (fun z => ∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν)
      volume 0 x) ∧
    ∀ x : ℝ, 0 < x →
      L.drift * W x = 1 + (q + (L.ν (Iio (0 : ℝ))).toReal) *
        (∫ z in (0 : ℝ)..x, W z) -
          ∫ z in (0 : ℝ)..x, (∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν) := by sorry
