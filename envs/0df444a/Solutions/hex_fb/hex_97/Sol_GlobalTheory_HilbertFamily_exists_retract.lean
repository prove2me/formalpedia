-- Prove2me | solution 1 for GlobalTheory.HilbertFamily.exists_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:54.148764+00:00
-- url     : https://prove2.me/submissions/2cd0005c-ca69-49fa-a06c-dc307a570ce5

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSetOfHilbertFunctionsFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.HilbertFamily
open MvPolynomial
namespace GlobalTheory.HilbertFamily
theorem _root_.solution {A σ : Type} [CommRing A] (I : Ideal (MvPolynomial σ A))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) :
    ∃ r : (MvPolynomial σ A ⧸ I) →ₗ[A] piece I e, r ∘ₗ (piece I e).subtype = LinearMap.id := by
  let f : MvPolynomial σ A →ₗ[A] piece I e :=
    LinearMap.codRestrict (piece I e)
      ((Ideal.Quotient.mkₐ A I).toLinearMap ∘ₗ homogeneousComponent e)
      fun F => ⟨_, homogeneousComponent_mem e F, rfl⟩
  have hf : I.restrictScalars A ≤ LinearMap.ker f := fun F hF =>
    Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (hI F hF e))
  refine ⟨((I.restrictScalars A).liftQ f hf) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv A I).symm.toLinearMap, ?_⟩
  ext ⟨_, F, hF, rfl⟩
  change Ideal.Quotient.mk I (homogeneousComponent e F) = Ideal.Quotient.mk I F
  rw [homogeneousComponent_of_mem hF, if_pos rfl]
end GlobalTheory.HilbertFamily
