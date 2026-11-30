-- Prove2me | solution 1 for Auto.leftBumpOneLong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:08:50.910594+00:00
-- url     : https://prove2.me/submissions/390daaf4-6f4e-4a62-bdf1-f5db12191841

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_2d.hex_d2.Thm_Auto_aux_leftBumpOneLong_tensor_whitney_dyadic
public import Theorems.hex_1f.hex_1d.Thm_Auto_aux_leftBumpOneLong_final_scalar
public import Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_dyadicVariationBound (C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2))
      (windowBasedBumpFunctions.phiFour b k) f.1 := by
  classical
  let R : ℝ := (2 : ℝ) ^ (-k)
  let C : ℝ := C_thetaPrimitive 2
  let c : ℝ := (16 * C ^ 2)⁻¹ * Real.rpow R (1 / 2 : ℝ)
  have hc : 0 < c := by
    dsimp [c, C]
    have hC : 0 < C_thetaPrimitive 2 := by
      norm_num [C_thetaPrimitive, C_uniPair]
    apply mul_pos
    · exact inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hC))
    · exact Real.rpow_pos_of_pos (by positivity) _
  by_cases hzero : phiFourSchwartz b k = 0
  · have hrawzero : (fun x : ℝ => windowBasedBumpFunctions.phiFour b k x) = 0 := by
      funext x
      rw [← phiFourSchwartz_apply]
      simp [hzero]
    change aux_dyadicVariationBound
      (C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2))
      (fun x : ℝ => windowBasedBumpFunctions.phiFour b k x) f.1
    rw [hrawzero]
    intro J hJ ell
    simp [aux_dyadicJumpEnergy, twistedDyadicJumpEnergy,
      aux_twistedAverageAtScale, aux_twistedAverage]
  · let Psi : WhitneyKernelData := aux_leftBumpOneLong_data b k hk hzero
    have hkernel : Psi.kernel = fun v => c * tensorSquare (phiFourSchwartz b k) v := by
      dsimp [Psi, aux_leftBumpOneLong_data, c, C, R]
      rfl
    have hdyadic := aux_leftBumpOneLong_tensor_whitney_dyadic hn
      (phiFourSchwartz b k) c hc Psi hkernel f
    have hscalar : 4 * (c⁻¹ * C_inductPositiveTermsReductionWhitney n) =
        C_leftBumpOneLong n * Real.rpow 2 ((k : ℝ) / 2) := by
      simpa [c, C, R] using aux_leftBumpOneLong_final_scalar n k
    rw [hscalar] at hdyadic
    simpa only [phiFourSchwartz_apply] using hdyadic
end Auto
