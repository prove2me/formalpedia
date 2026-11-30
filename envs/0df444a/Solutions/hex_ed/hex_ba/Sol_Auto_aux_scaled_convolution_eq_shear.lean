-- Prove2me | solution 1 for Auto.aux_scaled_convolution_eq_shear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:27.151883+00:00
-- url     : https://prove2.me/submissions/86796696-1067-49d0-acda-d9c74878fdaf

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (f psi : ℝ → ℝ) (_hf : Integrable f) (hfm : Measurable f)
    (hpsi : Integrable psi) (_hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ z : ℝ, |f z| ≤ C)
    (hmass : ∫ y : ℝ, psi y = 1)
    (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (∫ p : ℝ, f (x - p) * aux_realRescaled t psi p) - f x =
      ∫ y : ℝ, psi y * (f (x - t * y) - f x) := by
  have hA : Integrable (fun y : ℝ => f (x - t * y) * psi y) := by
    have hshiftMeas : AEStronglyMeasurable (fun y : ℝ => f (x - t * y)) :=
      (hfm.comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
    have hbound : ∀ᵐ y : ℝ, ‖f (x - t * y)‖ ≤ C := by
      filter_upwards [] with y
      simpa [Real.norm_eq_abs] using hC (x - t * y)
    simpa [mul_comm] using hpsi.bdd_mul hshiftMeas hbound
  have hB : Integrable (fun y : ℝ => f x * psi y) := hpsi.const_mul (f x)
  have hrescale :
      (∫ p : ℝ, f (x - p) * aux_realRescaled t psi p) =
      ∫ y : ℝ, f (x - t * y) * psi y := by
      let g : ℝ → ℝ := fun y => f (x - t * y) * psi y
      calc
        (∫ p : ℝ, f (x - p) * aux_realRescaled t psi p) =
            ∫ p : ℝ, t⁻¹ * g (t⁻¹ * p) := by
          apply integral_congr_ae
          filter_upwards [] with p
          dsimp [g, aux_realRescaled]
          field_simp
        _ = t⁻¹ * ∫ p : ℝ, g (t⁻¹ * p) := by rw [integral_const_mul]
        _ = t⁻¹ * (|t| * ∫ y : ℝ, g y) := by
          rw [Measure.integral_comp_inv_mul_left]
          simp only [smul_eq_mul]
        _ = ∫ y : ℝ, f (x - t * y) * psi y := by
          dsimp [g]
          rw [abs_of_pos ht]
          field_simp
  calc
    (∫ p : ℝ, f (x - p) * aux_realRescaled t psi p) - f x =
        (∫ y : ℝ, f (x - t * y) * psi y) - f x := by rw [hrescale]
    _ = (∫ y : ℝ, f (x - t * y) * psi y) - f x * ∫ y : ℝ, psi y := by
      rw [hmass, mul_one]
    _ = ∫ y : ℝ, f (x - t * y) * psi y - f x * psi y := by
      rw [← integral_const_mul]
      exact (integral_sub hA hB).symm
    _ = ∫ y : ℝ, psi y * (f (x - t * y) - f x) := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
end Auto
