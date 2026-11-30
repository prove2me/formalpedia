-- Prove2me | solution 1 for GlobalTheory.KaFiniteUnit.exists_complete_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:58:59.54836+00:00
-- url     : https://prove2.me/submissions/bb1fbe5c-edea-43bc-9d06-dcae28493d61

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TorsSqMap
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChangeStatement
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernelStatement
import Definitions.hex_3a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitudeStatement
import Definitions.hex_94.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DiscriminantEqJacobianCompleteIntersectionDvrStatement
import Definitions.hex_47.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZeros
import Theorems.hex_84.hex_9a.Thm_GlobalTheory_KaFiniteUnit_exists_common_field
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_exists_discreteValuationSubring_dominating_of_essFiniteType
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_localSubring_range_le_valuationSubring_iff_isLocalHom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaFiniteUnit
namespace GlobalTheory.KaFiniteUnit
theorem _root_.solution {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
    (f : O →+* F) (hf : Function.Injective f) (S : Finset F) :
    ∃ (L : Type) (_ : Field L) (σ : L →+* F) (V : ValuationSubring L) (j₀ : O →+* V) (O' : Type) (_ : CommRing O')
      (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : IsAdicComplete (IsLocalRing.maximalIdeal O') O')
      (c : V →+* O') (Ω : Type) (_ : Field Ω) (i : F →+* Ω) (g : O' →+* Ω),
      (∀ a ∈ S, a ∈ Set.range σ) ∧ σ.comp ((algebraMap V L).comp j₀) = f ∧ IsLocalHom (c.comp j₀) ∧
      Function.Injective g ∧ g.comp c = i.comp (σ.comp (algebraMap V L)) := by
  letI := f.toAlgebra
  haveI : FaithfulSMul O F := (faithfulSMul_iff_algebraMap_injective O F).2 hf
  letI := FractionRing.liftAlgebra O F
  let L := IntermediateField.adjoin (FractionRing O) (S : Set F)
  haveI : Algebra.EssFiniteType (FractionRing O) L :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite S.finite_toSet)
  haveI : Algebra.EssFiniteType O (FractionRing O) := Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors O)
  haveI : Algebra.EssFiniteType O L := Algebra.EssFiniteType.comp O (FractionRing O) L
  haveI : FaithfulSMul O L := (faithfulSMul_iff_algebraMap_injective O L).2 fun a b h => hf (congrArg Subtype.val h)
  obtain ⟨V, hV, hle⟩ := exists_discreteValuationSubring_dominating_of_essFiniteType (R := O) (L := L)
    (IsDiscreteValuationRing.not_isField O)
  obtain ⟨hm, hloc⟩ := (localSubring_range_le_valuationSubring_iff_isLocalHom _ V).1 hle
  let O' := AdicCompletion (IsLocalRing.maximalIdeal V) V
  have hc : Function.Injective (algebraMap V O') := algebraMap_adicCompletion_injective_of_dvr V
  have hc' : Function.Injective ((algebraMap O' (FractionRing O')).comp (algebraMap V O')) :=
    (IsFractionRing.injective O' _).comp hc
  let τ : L →+* FractionRing O' := IsFractionRing.lift (A := V) hc'
  obtain ⟨Ω, _, i, g, hg⟩ := exists_common_field (algebraMap L F) τ
  refine ⟨L, inferInstance, algebraMap L F, V, (algebraMap O L).codRestrict V hm, O', inferInstance, inferInstance,
    inferInstance, inferInstance, algebraMap V O', Ω, inferInstance, i, g.comp (algebraMap O' _), fun a ha => ?_,
    RingHom.ext fun _ => rfl, RingHom.isLocalHom_comp _ _, g.injective.comp (IsFractionRing.injective O' _),
    RingHom.ext fun v => ?_⟩
  · exact ⟨⟨a, IntermediateField.subset_adjoin _ _ ha⟩, rfl⟩
  · have e : algebraMap O' (FractionRing O') (algebraMap V O' v) = τ (algebraMap V L v) :=
      (IsFractionRing.lift_algebraMap hc' v).symm
    change g (algebraMap O' (FractionRing O') (algebraMap V O' v)) = i (algebraMap L F (algebraMap V L v))
    rw [e]
    exact RingHom.congr_fun hg _
end GlobalTheory.KaFiniteUnit
