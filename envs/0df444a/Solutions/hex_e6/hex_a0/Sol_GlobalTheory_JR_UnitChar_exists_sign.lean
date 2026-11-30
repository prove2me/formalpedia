-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.exists_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:22:53.0086+00:00
-- url     : https://prove2.me/submissions/85603c5a-8c11-493e-979f-4e5048ea2458

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_38.hex_3d.Thm_GlobalTheory_JR_UnitChar_bddPow_refl
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_JR_UnitChar_refl_mulVec
import Theorems.hex_a7.hex_51.Thm_GlobalTheory_JR_UnitChar_col_mul
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_JR_UnitChar_star_single_one
import Theorems.hex_09.hex_ea.Thm_GlobalTheory_JR_UnitChar_bddPow_one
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
theorem _root_.solution [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (h2 : (2 : E) ≠ 0)
    (g : unitaryGroup (Fin r) E) (k : Fin r)
    (hg : ∀ i : Fin r, k < i → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) :
    ∃ D : unitaryGroup (Fin r) E, BddPow D ∧
      (∀ i : Fin r, k < i → col ((D * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) ∧
      ((D * g : unitaryGroup (Fin r) E) : Matrix (Fin r) (Fin r) E) k k ≠ 1 := by
  by_cases hk : (g : Matrix (Fin r) (Fin r) E) k k = 1
  · have hN : star (Pi.single k (1 : E)) ⬝ᵥ Pi.single k 1 = (2 : E)⁻¹ + star (2 : E)⁻¹ := by
      rw [star_single_one, star_inv₀, star_ofNat, dotProduct_single, Pi.single_eq_same, mul_one, ← two_mul,
        mul_inv_cancel₀ h2]
    refine ⟨refl (Pi.single k 1) 2⁻¹ (inv_ne_zero h2) hN, bddPow_refl hstar _ _ _ _, ?_, ?_⟩
    · intro i hi
      rw [MulMemClass.coe_mul, col_mul, refl_mulVec, hg i hi, star_single_one, dotProduct_single,
        Pi.single_apply, if_neg (ne_of_gt hi), zero_mul, mul_zero, zero_smul, sub_zero]
    · have h := congrFun (col_mul (refl (Pi.single k (1 : E)) 2⁻¹ (inv_ne_zero h2) hN : Matrix (Fin r) (Fin r) E)
        (g : Matrix (Fin r) (Fin r) E) k) k
      rw [refl_mulVec, star_single_one, single_dotProduct] at h
      rw [MulMemClass.coe_mul]
      change col _ k k ≠ 1
      rw [h]
      simp only [col, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hk, inv_inv, one_mul, mul_one]
      intro h'
      apply h2
      linear_combination -h'
  · exact ⟨1, bddPow_one, by simpa using hg, by simpa using hk⟩
end GlobalTheory.JR.UnitChar
