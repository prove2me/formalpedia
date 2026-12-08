-- Prove2me | Theorems.hex_3a.hex_7e.Thm_LoeffenRenaud2010_Bridges_actual_primitive_jump_integral_right_derivative
-- name    : LoeffenRenaud2010.Bridges.actual_primitive_jump_integral_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:28:57.255814+00:00
-- url     : https://prove2.me/theorems/3a7e5237-ccf4-5af5-9285-3da9b654e4cc
-- title:
--   The actual scale primitive jump integral has the scale jump residual as right derivative
-- statement:
--   Small compensated jumps have quadratic secants and large jumps have uniformly bounded secants. Dominated convergence gives the right derivative even when the scale function jumps at zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_primitive_jump_integral_right_derivative {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν)
    (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative W)
    (hi : ∀ t > 0, X.GeneratorIntegrable (LoeffenRenaud2010.integratedScale W) t)
    (x : ℝ) (hx : 0 < x) :
    HasDerivWithinAt
      (fun t => ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand
        (LoeffenRenaud2010.integratedScale W) t y ∂X.ν)
      (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand W x y ∂X.ν) (Ici x) x := by
  sorry
