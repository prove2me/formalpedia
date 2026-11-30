-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_prismForm_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:08.493909+00:00
-- url     : https://prove2.me/submissions/5201a8f6-405e-4dc1-8361-974df8bafccf

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
public import Theorems.hex_4d.hex_65.Thm_Auto_aux_prismBrascampLiebForm_finset_sum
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
    {n J : ℕ} (hn : 1 ≤ n) (M : Fin J → MKernel 1)
    (hM : ∀ j, MemW0 (M j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismForm n 1 (by omega) hn (fun y => ∑ j, M j y) (fun i x => F i x) =
      ∑ j, prismForm n 1 (by omega) hn (M j) (fun i x => F i x) := by
  have hK (j : Fin J) : MemW0 (mToK 1 (by omega) (M j)) :=
    mToK_memW0 n 1 (by omega) hn _ (hM j)
  unfold prismForm
  rw [aux_mToK_finset_sum 1 J (by omega) M hM]
  exact aux_prismBrascampLiebForm_finset_sum n 1 J (by omega) hn
    (fun j => mToK 1 (by omega) (M j)) hK F
end Auto
