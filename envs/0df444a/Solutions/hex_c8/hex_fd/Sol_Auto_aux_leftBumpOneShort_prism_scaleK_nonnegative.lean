-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_prism_scaleK_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:10.651831+00:00
-- url     : https://prove2.me/submissions/1a85635e-85e1-4a47-8a99-dd2d16f3c4d6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_48.hex_b1.Thm_Auto_aux_leftBumpOneShort_prism_scaleK_eq_tensor
public import Theorems.hex_0f.hex_b8.Thm_Auto_aux_aToLambda_mToK_oneTensorSquare_eq
public import Theorems.hex_2c.hex_6a.Thm_Auto_aux_aToLambda_oneTensorSquare_memW0
public import Theorems.hex_20.hex_27.Thm_Auto_aux_prism_one_rankOne_nonnegative
public import Theorems.hex_cc.hex_0c.Thm_Auto_mToK_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    0 ≤ prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
      (aux_leftBumpOneShort_scaleK s psi t) (fun i x => F i x) := by
  rw [aux_leftBumpOneShort_prism_scaleK_eq_tensor d s hs psi t ht F]
  apply mul_nonneg (inv_nonneg.mpr ht.le)
  apply aux_prism_one_rankOne_nonnegative (d + 1) (by omega) 1 (by norm_num)
    (aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht)) F
  · exact mToK_memW0 (d + 1) 1 (by omega) (by omega) _
      (Auto.aux_aToLambda.oneTensorSquare_memW0
        (aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht)))
  · intro u
    rw [Auto.aux_aToLambda.mToK_oneTensorSquare_eq]
    ring
end Auto
