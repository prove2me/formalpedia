-- Prove2me | solution 1 for GlobalTheory.KaFiniteUnit.eq_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:58:48.380189+00:00
-- url     : https://prove2.me/submissions/66d1f37a-f4de-4010-8c62-83df9f293840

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
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c2.hex_ed.Thm_GlobalTheory_KaLift_apply_closedPoint_eq
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_KaLift_eq_of_apply_eq
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5e.hex_bc.Thm_GlobalTheory_eq_of_isLocalRing_of_unramified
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaFiniteUnit
namespace GlobalTheory.KaFiniteUnit
theorem _root_.solution (laws : Out.Laws) {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : KeyIn R) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : IsUnit (N : R)) {a b : Pt x} (ha : a ^ N = 1) (hb : b ^ N = 1) (p : Sp R) (h : a.left p = b.left p) :
    a = b := by
  obtain ⟨-, -, -, het, -⟩ := laws.mulN (Sp R) x.P _ hN1
  haveI := het (by
    have := hN.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    rwa [map_natCast] at this)
  haveI := x.P.isAb.proper
  have e₁ := KaLift.apply_closedPoint_eq x.P.A.hom a.left b.left (Over.w _) (Over.w _) p h
  have e₂ : spMap (IsLocalRing.residue R) (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  have e₃ : ∀ c : Pt x, (spMap (IsLocalRing.residue R) ≫ c.left) ≫ x.P.A.hom = spMap (IsLocalRing.residue R) :=
    fun c => (Category.assoc _ _ _).trans ((congrArg (spMap (IsLocalRing.residue R) ≫ ·) (Over.w c)).trans
      (Category.comp_id _))
  have e₄ := KaLift.eq_of_apply_eq x.P.A.hom _ IsLocalRing.residue_surjective _ _ (e₃ a) (e₃ b)
    ((congrArg a.left e₂).trans (e₁.trans (congrArg b.left e₂).symm))
  have e₅ : a ≫ Out.mulA x.P.A N = b ≫ Out.mulA x.P.A N := by
    rw [Out.mulA, MonObj.comp_pow, MonObj.comp_pow, Category.comp_id, Category.comp_id, ha, hb]
  exact Over.OverMorphism.ext (eq_of_isLocalRing_of_unramified (R := CommRingCat.of R) (Out.mulA x.P.A N).left
    (congrArg CommaMorphism.left e₅) (spMap (IsLocalRing.residue R)) ⟨_, e₂⟩ e₄)
end GlobalTheory.KaFiniteUnit
