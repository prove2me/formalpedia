-- Prove2me | solution 1 for GlobalTheory.GLq.IpCuspProd.hcL_single
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:10:47.185516+00:00
-- url     : https://prove2.me/submissions/e3393038-f959-457a-b85d-9b823e0cf5aa

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubsetStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.IpCuspProd
variable {g : ℕ} [Fact g.Prime]
theorem solution (d : ℕ) (χ : Gn g d → ℂ) (hχ : IsClass χ) : hcL [⟨d, χ⟩] d = χ := by
  funext x
  show hcT d 0 (fun x y => χ x * (fun _ _ => (1 : ℂ)) 0 y) d x = χ x
  unfold hcT
  have htl : ∀ z : Gn g d, tl d (z : Mt g d) = (z : Mt g d) := by
    intro z; ext i j; simp [tl, entN]
  have hP : ∀ M : Mt g d, InPar d M := fun M i j _ hi => absurd i.isLt (not_lt.2 hi)
  have hT : ∀ z : Gn g d, toG (z : Mt g d) = z := by
    intro z
    unfold toG
    rw [dif_pos z.isUnit]
    exact Units.ext rfl
  simp only [hP, if_true, htl, hT, mul_one]
  have hcl : ∀ y : Gn g d, χ (y⁻¹ * x * y) = χ x := by
    intro y
    have := hχ x y⁻¹
    rwa [inv_inv] at this
  simp only [hcl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Gn g d) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  field_simp
