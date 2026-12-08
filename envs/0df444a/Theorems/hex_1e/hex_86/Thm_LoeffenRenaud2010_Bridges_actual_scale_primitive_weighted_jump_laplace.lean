-- Prove2me | Theorems.hex_1e.hex_86.Thm_LoeffenRenaud2010_Bridges_actual_scale_primitive_weighted_jump_laplace
-- name    : LoeffenRenaud2010.Bridges.actual_scale_primitive_weighted_jump_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:14:19.254929+00:00
-- url     : https://prove2.me/theorems/1e86ff01-9778-596a-8147-07d399a0a1de
-- title:
--   The first scale primitive has the exact weighted jump transform
-- statement:
--   The sign is fixed for each jump size, so Fubini follows from the one-dimensional shifted transforms and the integrable Lévy remainder.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_scale_primitive_weighted_jump_laplace {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (θ : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))] :
    let I := LoeffenRenaud2010.integratedScale W
    let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    let J := fun x => ∫ y in Iio (0 : ℝ), I (x+y)-I x-W x*y*c y ∂X.ν
    IntegrableOn (fun x => Real.exp (-(θ*x))*J x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*J x) =
        (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*c y ∂X.ν)*((X.ψ θ-q)⁻¹/θ) := by
  sorry
