-- Prove2me | solution 1 for Auto.aux_windowRescale_integral_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:25.00774+00:00
-- url     : https://prove2.me/submissions/c0385fc4-538d-4293-9ab7-8f87ec71fe74

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, ‖aux_windowRescale phi t x‖) = ∫ y : ℝ, ‖phi y‖ := by
  unfold aux_windowRescale
  calc
    (∫ x : ℝ, ‖t⁻¹ * phi (t⁻¹ * x)‖) =
        t⁻¹ * ∫ x : ℝ, ‖phi (t⁻¹ * x)‖ := by
      rw [show (fun x : ℝ => ‖t⁻¹ * phi (t⁻¹ * x)‖) =
          fun x : ℝ => t⁻¹ * ‖phi (t⁻¹ * x)‖ by
            funext x
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)],
        integral_const_mul]
    _ = t⁻¹ * (|t| * ∫ y : ℝ, ‖phi y‖) := by
      rw [MeasureTheory.Measure.integral_comp_inv_mul_left (fun y : ℝ => ‖phi y‖) t,
        smul_eq_mul]
    _ = ∫ y : ℝ, ‖phi y‖ := by
      rw [abs_of_pos ht]
      field_simp
end Auto
