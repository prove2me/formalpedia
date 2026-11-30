-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.exists_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:22:49.793123+00:00
-- url     : https://prove2.me/submissions/e56dd514-7d9c-4cd7-9f38-b6f43378b216

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_38.hex_3d.Thm_GlobalTheory_JR_UnitChar_bddPow_refl
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_JR_UnitChar_refl_mulVec
import Theorems.hex_a7.hex_51.Thm_GlobalTheory_JR_UnitChar_col_mul
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_JR_UnitChar_col_orth
import Theorems.hex_a5.hex_8c.Thm_GlobalTheory_JR_UnitChar_entry_zero_of_col
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_JR_UnitChar_star_single_one
import Theorems.hex_cd.hex_4c.Thm_GlobalTheory_UnitWitt_refl_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖)
    (g : unitaryGroup (Fin r) E) (k : Fin r)
    (hg : ∀ i : Fin r, k < i → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1)
    (hk : (g : Matrix (Fin r) (Fin r) E) k k ≠ 1) :
    ∃ R : unitaryGroup (Fin r) E, BddPow R ∧
      ∀ i : Fin r, k ≤ i → col ((R * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i = Pi.single i 1 := by
  set w := col (g : Matrix (Fin r) (Fin r) E) k with hw
  have hww : star w ⬝ᵥ w = 1 := by rw [hw, col_orth, Matrix.one_apply_eq]
  have hwk : w k = (g : Matrix (Fin r) (Fin r) E) k k := rfl
  have hwi : ∀ i, k < i → w i = 0 := fun i hi => entry_zero_of_col g (ne_of_gt hi) (hg i hi)
  set v := w - Pi.single k 1 with hv
  set a := 1 - w k with ha_def
  have ha : a ≠ 0 := sub_ne_zero.2 (by rw [hwk]; exact Ne.symm hk)
  have hvw : star v ⬝ᵥ w = a := by
    rw [hv, star_sub, sub_dotProduct, hww, star_single_one, single_dotProduct, one_mul]
  have hN : star v ⬝ᵥ v = a + star a := by
    rw [dotProduct_sub, hvw, star_sub, sub_dotProduct, star_single_one, single_dotProduct, dotProduct_single,
      Pi.single_eq_same, Pi.star_apply, ha_def, star_sub, star_one]
    try simp only [Pi.sub_apply, Pi.single_eq_same, Pi.star_apply, star_sub, star_one]
    ring
  refine ⟨refl v a ha hN, bddPow_refl hstar _ _ _ _, fun i hi => ?_⟩
  rcases eq_or_lt_of_le hi with h | h
  · subst h
    rw [MulMemClass.coe_mul, col_mul, refl_mulVec, ← hw, hvw, inv_mul_cancel₀ ha, one_smul, hv, sub_sub_cancel]
  · rw [MulMemClass.coe_mul, col_mul, refl_mulVec, hg i h, dotProduct_single, mul_one]
    have : v i = 0 := by rw [hv, Pi.sub_apply, hwi i h, Pi.single_apply, if_neg (ne_of_gt h), sub_zero]
    rw [Pi.star_apply, this, star_zero, mul_zero, zero_smul, sub_zero]
end GlobalTheory.JR.UnitChar
