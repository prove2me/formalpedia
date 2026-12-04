-- Prove2me | solution 1 for GlobalTheory.GeomIrr.residueField_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:23.621218+00:00
-- url     : https://prove2.me/submissions/509a4bfc-a07e-4800-9620-f954859476f8

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeomIrr
open AlgebraicGeometry CategoryTheory Limits
namespace GlobalTheory.GeomIrr
theorem _root_.solution {k K : CommRingCat.{0}} {X : Scheme.{0}} (s : X ⟶ Spec k) (i : k ⟶ K)
    (x : ↥(pullback s (Spec.map i))) (S : Subfield ((pullback s (Spec.map i)).residueField x))
    (h1 : ∀ a, ((pullback.fst s (Spec.map i)).residueFieldMap x).hom a ∈ S)
    (h2 : ∀ a, (Spec.preimage ((pullback s (Spec.map i)).fromSpecResidueField x ≫ pullback.snd _ _)).hom a ∈ S) :
    S = ⊤ := by
  let P := pullback s (Spec.map i)
  let φ : X.residueField (pullback.fst s (Spec.map i) x) ⟶ CommRingCat.of S :=
    CommRingCat.ofHom (((pullback.fst s (Spec.map i)).residueFieldMap x).hom.codRestrict S h1)
  let ψ : K ⟶ CommRingCat.of S :=
    CommRingCat.ofHom ((Spec.preimage (P.fromSpecResidueField x ≫ pullback.snd _ _)).hom.codRestrict S h2)
  let j : CommRingCat.of S ⟶ P.residueField x := CommRingCat.ofHom S.subtype
  have e1 : φ ≫ j = (pullback.fst s (Spec.map i)).residueFieldMap x := rfl
  have e2 : ψ ≫ j = Spec.preimage (P.fromSpecResidueField x ≫ pullback.snd _ _) := rfl
  have f1 : Spec.map j ≫ Spec.map φ ≫ X.fromSpecResidueField _ = P.fromSpecResidueField x ≫ pullback.fst _ _ := by
    rw [← Spec.map_comp_assoc, e1, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have f2 : Spec.map j ≫ Spec.map ψ = P.fromSpecResidueField x ≫ pullback.snd _ _ := by
    rw [← Spec.map_comp, e2, Spec.map_preimage]
  have w : (Spec.map φ ≫ X.fromSpecResidueField _) ≫ s = Spec.map ψ ≫ Spec.map i := by
    obtain ⟨u, hu⟩ := Spec.map_surjective ((Spec.map φ ≫ X.fromSpecResidueField _) ≫ s)
    have h : Spec.map j ≫ Spec.map u = Spec.map j ≫ Spec.map (i ≫ ψ) := by
      rw [hu, Spec.map_comp, reassoc_of% f2, Category.assoc, reassoc_of% f1, pullback.condition]
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
    haveI : Mono j := ConcreteCategory.mono_of_injective j Subtype.val_injective
    rw [← hu, (cancel_mono j).1 h, Spec.map_comp]
  have h : Spec.map j ≫ pullback.lift _ _ w = P.fromSpecResidueField x := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, f1]
    · rw [Category.assoc, pullback.lift_snd, f2]
  haveI : SurjectiveOnStalks (Spec.map j ≫ pullback.lift _ _ w) := by rw [h]; infer_instance
  haveI : SurjectiveOnStalks (Spec.map j) := .of_comp _ (pullback.lift _ _ w)
  have hs : Function.Surjective j.hom :=
    RingHom.surjectiveOnStalks_iff_of_isLocalHom.1 (SurjectiveOnStalks.Spec_iff.1 this)
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, rfl⟩ := hs a
  exact b.2
end GlobalTheory.GeomIrr
