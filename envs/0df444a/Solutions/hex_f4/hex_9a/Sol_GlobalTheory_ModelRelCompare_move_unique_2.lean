-- Prove2me | solution 2 for GlobalTheory.ModelRelCompare.move_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:17:43.011696+00:00
-- url     : https://prove2.me/submissions/38d197d3-dba5-4326-b2ab-50bc0c30464b

import Mathlib
import Definitions.hex_9b.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LevelActionTransitions
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_b8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjRigidClosed
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c6.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsometryLift
import Definitions.hex_b3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsoDifferBySimilitude
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_b1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianDescentTameQuotient
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCmTripleMapDescendGroupQuotient
import Definitions.hex_13.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleOfFiniteQuotient
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Theorems.hex_66.hex_e7.Thm_GlobalTheory_ModelRelCompare_isReduced_XF
import Theorems.hex_d5.hex_f5.Thm_GlobalTheory_ModelRelCompare_comp_over
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_48.hex_91.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelActionTransitions_exists_sends
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_ObjComp_objMap_comp
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_obj_rigid_closed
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
noncomputable section
open GlobalTheory GlobalTheory.ModelRelCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ModelCompare GlobalTheory.Models
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open IndefiniteRowSideFullHecke.LevelActionTransitions (KMax Sends FixesLevel modulus cls exists_sends)
variable (Y : Model Xo c β)
namespace GlobalTheory.ModelRelCompare
theorem _root_.solution {r r' : Xo.XF c ⟶ Xo.XF c} (ν : SABMap Y.oF.t Y.oF.t r) (ν' : SABMap Y.oF.t Y.oF.t r')
    (hr : r ≫ pullback.snd _ _ = pullback.snd _ _) (hr' : r' ≫ pullback.snd _ _ = pullback.snd _ _)
    (hM : ∀ a, ∃ x : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G,
      x.left ≫ ν.φ = r ≫ (Y.oF.eta a).left ∧ x.left ≫ ν'.φ = r' ≫ (Y.oF.eta a).left)
    (hA : ∀ a, ∃ x : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G,
      x.left ≫ ν.φ = r ≫ (Y.oF.etaA a).left ∧ x.left ≫ ν'.φ = r' ≫ (Y.oF.etaA a).left) :
    r = r' ∧ ν.φ = ν'.φ := by
  let o := objOfSABMap Y.oF ν
  have e₁ : ∀ a, (o.eta a).left ≫ ν.φ = r ≫ (Y.oF.eta a).left := (objMapOfSABMap Y.oF ν).eta
  have e₂ : ∀ a, (o.etaA a).left ≫ ν.φ = r ≫ (Y.oF.etaA a).left := (objMapOfSABMap Y.oF ν).etaA
  have e₁' : ∀ a, (o.eta a).left ≫ ν'.φ = r' ≫ (Y.oF.eta a).left := fun a => by
    obtain ⟨x, h, h'⟩ := hM a
    obtain rfl := sec_eq_secPull ν h
    exact h'
  have e₂' : ∀ a, (o.etaA a).left ≫ ν'.φ = r' ≫ (Y.oF.etaA a).left := fun a => by
    obtain ⟨x, h, h'⟩ := hA a
    obtain rfl := sec_eq_secPull ν h
    exact h'
  have key : ∀ {q : Xo.XF c ⟶ Xo.XF c} (n : SABMap o.t Y.oF.t q), (∀ a, (o.eta a).left ≫ n.φ = q ≫ (Y.oF.eta a).left) →
      (∀ a, (o.etaA a).left ≫ n.φ = q ≫ (Y.oF.etaA a).left) → Nonempty (ObjMap o Xo.univ (q ≫ pullback.fst _ _)) :=
    fun n h₁ h₂ => (ObjComp.objMap_comp Y.m0 (⟨n, h₁, h₂⟩ : ObjMap o Y.oF _)).nonempty
  have hf : r ≫ pullback.fst _ _ = r' ≫ pullback.fst _ _ :=
    (Xo.rep _ _ (isReduced_XF Xo c).1 o).unique ⟨Category.assoc _ _ _, key ν e₁ e₂⟩
      ⟨by rw [Category.assoc, comp_over hr', comp_over hr], key ν' e₁' e₂'⟩
  obtain rfl : r = r' := pullback.hom_ext hf (hr.trans hr'.symm)
  exact ⟨rfl, obj_rigid_closed abelianSchemeLaws_all.1 E H D l _ _ _ _ _ _ _ _ Y.oF o r (Or.inl (isReduced_XF Xo c).1)
    ν ν' fun a => ⟨_, e₁ a, e₁' a⟩⟩
end GlobalTheory.ModelRelCompare
