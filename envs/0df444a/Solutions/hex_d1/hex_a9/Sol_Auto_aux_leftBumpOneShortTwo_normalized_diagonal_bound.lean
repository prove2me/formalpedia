-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_normalized_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:54.371112+00:00
-- url     : https://prove2.me/submissions/51ce36e6-9702-4f3f-85e9-360c25370787

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_7b.hex_17.Thm_Auto_aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (hk : k ≤ -1)
    (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane =>
          (16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter)⁻¹ *
            Real.rpow 2 ((k : ℝ) / 2) *
            integralFctKernel
              (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
              (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤ 1 := by
  let D : ℝ := 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter
  have hD : 0 < D := by
    dsimp [D]
    have haux : 0 < C_leftBumpOneShortTwoAuxiliary := by
      unfold C_leftBumpOneShortTwoAuxiliary
      have hprim : 0 < C_thetaPrimitive 2 := by
        norm_num [C_thetaPrimitive, C_uniPair]
      exact hprim.trans_le (le_max_left _ _)
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos haux))
      (by norm_num [C_thetaTOffcenter])
  have hraw := aux_leftBumpOneShortTwo_raw_scaled_diagonal_bound b k hk m hm z
  have hformula :
      (fun x : ℝ => aux_planeFourier
        (fun v : RealPlane => D⁻¹ *
          (Real.rpow 2 ((k : ℝ) / 2) *
            integralFctKernel
              (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
              (WithLp.toLp 2 ![v.1, v.2])))
        (WithLp.toLp 2 ![x, -x])) =
      fun x => (D⁻¹ : ℂ) * aux_planeFourier
        (fun v : RealPlane =>
          Real.rpow 2 ((k : ℝ) / 2) *
            integralFctKernel
              (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
              (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x]) := by
    funext x
    rw [aux_leftBumpOneShort_planeFourier_const_mul]
    norm_cast
  have hkernel :
      (fun v : RealPlane =>
        (16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter)⁻¹ *
          Real.rpow 2 ((k : ℝ) / 2) *
          integralFctKernel
            (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
            (WithLp.toLp 2 ![v.1, v.2])) =
      fun v => D⁻¹ *
        (Real.rpow 2 ((k : ℝ) / 2) *
          integralFctKernel
            (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
            (WithLp.toLp 2 ![v.1, v.2])) := by
    funext v
    dsimp [D]
    ring
  rw [hkernel, hformula, iteratedDeriv_const_mul_field, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hD]
  calc
    D⁻¹ * ‖iteratedDeriv m
        (fun x : ℝ => aux_planeFourier
          (fun v : RealPlane =>
            Real.rpow 2 ((k : ℝ) / 2) *
              integralFctKernel
                (fun y : ℝ => tBumpSchwartz (phiFourSchwartz b k) y)
                (WithLp.toLp 2 ![v.1, v.2]))
          (WithLp.toLp 2 ![x, -x])) z‖ ≤ D⁻¹ * D :=
      mul_le_mul_of_nonneg_left (by simpa [D] using hraw)
        (inv_nonneg.mpr hD.le)
    _ = 1 := by field_simp [ne_of_gt hD]
end Auto
