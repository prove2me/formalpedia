-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_normalized_diagonal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:26.299221+00:00
-- url     : https://prove2.me/submissions/8300a067-89b0-4b1a-8ea8-d54a18b9096a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a1.hex_8e.Thm_Auto_aux_leftBumpOneShort_planeFourier_normalize_diagonal
public import Theorems.hex_5d.hex_a7.Thm_Auto_aux_leftBumpOneShort_raw_scaled_diagonal_bound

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
          (aux_leftBumpOneShort_whitneyNormalizer)⁻¹ *
            Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) *
            integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
              (WithLp.toLp 2 ![v.1, v.2]))
        (WithLp.toLp 2 ![x, -x])) z‖ ≤ 1 := by
  let D : ℝ := aux_leftBumpOneShort_whitneyNormalizer
  let P : ℝ := Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)
  let M : RealPlane → ℝ := fun v => P *
    integralFctKernel (fun y : ℝ => phiFourSchwartz b k y)
      (WithLp.toLp 2 ![v.1, v.2])
  have hraw : ‖iteratedDeriv m
      (fun x : ℝ => aux_planeFourier M (WithLp.toLp 2 ![x, -x])) z‖ ≤ D := by
    simpa only [D, P, M] using
      aux_leftBumpOneShort_raw_scaled_diagonal_bound b k hk m hm z
  have hnorm := aux_leftBumpOneShort_planeFourier_normalize_diagonal D
    (by simpa only [D] using aux_leftBumpOneShort_whitneyNormalizer_pos)
    M m z hraw
  simpa only [D, P, M, mul_assoc] using hnorm
end Auto
