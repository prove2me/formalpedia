-- Prove2me | solution 1 for GlobalTheory.KeyLine.mem_range_of_forall_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:03:56.802905+00:00
-- url     : https://prove2.me/submissions/899ad85a-993b-4f5f-bb15-8cef7b5cbfb5

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_81.hex_bb.Thm_GlobalTheory_KeyLine_exists_common_field
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_84.hex_9a.Thm_GlobalTheory_KaFiniteUnit_exists_common_field
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial TensorProduct
open GlobalTheory GlobalTheory.KeyLine
namespace GlobalTheory.KeyLine
theorem _root_.solution {F E : Type} [Field F] [CharZero F] [Field E] (i : F →+* E) (κ : E)
    (h : ∀ (L : Type) [Field L] (g₁ g₂ : E →+* L), g₁.comp i = g₂.comp i → g₁ κ = g₂ κ) : ∃ c, i c = κ := by
  letI := i.toAlgebra
  let D : IntermediateField F E := IntermediateField.adjoin F {κ}
  have key : ∀ (L : Type) [Field L] [Algebra F L] (f₁ f₂ : D →ₐ[F] L), f₁ = f₂ := by
    intro L _ _ f₁ f₂
    obtain ⟨L₁, _, i₁, g₁, e₁⟩ := exists_common_field f₁.toRingHom D.val.toRingHom
    obtain ⟨L₂, _, i₂, g₂, e₂⟩ := exists_common_field f₂.toRingHom D.val.toRingHom
    obtain ⟨L₃, _, j₁, j₂, e₃⟩ := exists_common_field i₁ i₂
    have a₁ : ∀ d : D, i₁ (f₁ d) = g₁ d := fun d => RingHom.congr_fun e₁ d
    have a₂ : ∀ d : D, i₂ (f₂ d) = g₂ d := fun d => RingHom.congr_fun e₂ d
    have a₃ : ∀ d : L, j₁ (i₁ d) = j₂ (i₂ d) := fun d => RingHom.congr_fun e₃ d
    have e : j₁ (g₁ κ) = j₂ (g₂ κ) := h L₃ (j₁.comp g₁) (j₂.comp g₂) (RingHom.ext fun c => by
      have b₁ := a₁ (algebraMap F D c)
      have b₂ := a₂ (algebraMap F D c)
      rw [AlgHom.commutes] at b₁ b₂
      exact (congrArg j₁ b₁.symm).trans ((a₃ _).trans (congrArg j₂ b₂)))
    refine IntermediateField.algHom_ext_of_eq_adjoin F (S := D) rfl fun y hy => ?_
    obtain rfl : y = κ := hy
    refine i₁.injective (j₁.injective ?_)
    exact (congrArg j₁ (a₁ ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩)).trans (e.trans
      ((congrArg j₂ (a₂ ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩)).symm.trans (a₃ _).symm))
  have key' : ∀ (L : Type) [Field L] (f₁ f₂ : D →+* L),
      f₁.comp (algebraMap F D) = f₂.comp (algebraMap F D) → f₁ = f₂ := by
    intro L _ f₁ f₂ hf
    letI := (f₁.comp (algebraMap F D)).toAlgebra
    exact congrArg AlgHom.toRingHom (key L ⟨f₁, fun _ => rfl⟩ ⟨f₂, fun c => (RingHom.congr_fun hf c).symm⟩)
  haveI : IsPurelyInseparable F D := by
    haveI : Nonempty (D →+* AlgebraicClosure E) := ⟨(algebraMap E _).comp D.val.toRingHom⟩
    refine IsPurelyInseparable.of_injective_comp_algebraMap F D (AlgebraicClosure E) fun f₁ f₂ hf => ?_
    exact key' _ f₁ f₂ hf
  obtain ⟨c, hc⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable F D
    ⟨κ, IntermediateField.mem_adjoin_simple_self F κ⟩
  exact ⟨c, congrArg Subtype.val hc⟩
end GlobalTheory.KeyLine
