-- Prove2me | solution 1 for Auto.aux_fourierReal_standardBumpRescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:28:10.830699+00:00
-- url     : https://prove2.me/submissions/9ef3b400-78c0-43bd-bccd-c05f45eafabd

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (t : ℝ) (ht : 0 < t) (u : ℝ) :
    aux_fourierReal (standardBumpRescale t) u =
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) (t * u) := by
  rw [← aux_fourierReal_eq_fourier standardBump (t * u)]
  unfold aux_fourierReal
  let g : ℝ → ℂ := fun q => (standardBump q : ℂ) * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (q : ℂ) * ((t * u : ℝ) : ℂ)))
  calc
    (∫ x : ℝ, (standardBumpRescale t x : ℂ) * Complex.exp
        (-((2 : ℂ) * Real.pi * Complex.I * x * u))) =
        ∫ x : ℝ, (t⁻¹ : ℂ) * g (t⁻¹ * x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [g, standardBumpRescale]
      have hphase : Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * (x : ℂ) * (u : ℂ))) =
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * ((t⁻¹ * x : ℝ) : ℂ) *
            ((t * u : ℝ) : ℂ))) := by
        congr 1
        push_cast
        field_simp [ne_of_gt ht]
      rw [hphase]
      push_cast
      ring
    _ = (t⁻¹ : ℂ) * ∫ x : ℝ, g (t⁻¹ * x) := by
      rw [integral_const_mul]
    _ = (t⁻¹ : ℂ) * (|t| • ∫ y : ℝ, g y) := by
      rw [Measure.integral_comp_inv_mul_left]
    _ = ∫ y : ℝ, g y := by
      rw [abs_of_pos ht]
      field_simp [ne_of_gt ht]
      rw [Complex.real_smul]
    _ = ∫ x : ℝ, (standardBump x : ℂ) * Complex.exp
        (-((2 : ℂ) * Real.pi * Complex.I * (x : ℂ) * ((t * u : ℝ) : ℂ))) := by
      rfl
end Auto
