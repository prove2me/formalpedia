-- Prove2me | solution 1 for GlobalTheory.FinitePartGeneric.exists_normal_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:41:32.427585+00:00
-- url     : https://prove2.me/submissions/1c3ece5f-0ad1-45d4-93f6-9aeda6511c5f

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_d7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOfIsPullF
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_37.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralClosureFiniteLocalOfIsAdicComplete
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_a4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartImageGeneric
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d7.hex_2d.Thm_GlobalTheory_CompleteFiniteExtension_isAdicComplete_of_finite_local
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_integralClosure_finite_local_of_isAdicComplete
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_70.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_T0_FiniteAlgebraLocalCompletion_map_maximalIdeal_le_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinitePartGeneric
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
namespace GlobalTheory.FinitePartGeneric
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R]
    (hR : AdmBase R (maximalIdeal R)) (F : Type) [Field F] [Algebra (FractionRing R) F] (A : Type) [CommRing A]
    [Algebra R A] [Module.Finite R A] (ψ : A →+* F)
    (hψ : ∀ r, ψ (algebraMap R A r) = algebraMap (FractionRing R) F (algebraMap R _ r)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (_ : Algebra (FractionRing R') F)
      (a : A →+* R'), AdmBase R' (maximalIdeal R') ∧
      (maximalIdeal R).map (a.comp (algebraMap R A)) ≤ maximalIdeal R' ∧
      ∀ y, algebraMap (FractionRing R') F (algebraMap R' _ (a y)) = ψ y := by
  obtain ⟨h₁, -, h₃, h₄⟩ := hR
  letI : Algebra R F := ((algebraMap (FractionRing R) F).comp (algebraMap R _)).toAlgebra
  have : IsScalarTower R (FractionRing R) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A →ₐ[R] F := { ψ with commutes' := hψ }
  have hi : ∀ y, IsIntegral R (ψ y) := fun y => (Algebra.IsIntegral.isIntegral (R := R) y).map ψ'
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  let L := IntermediateField.adjoin (FractionRing R) (ψ '' s)
  have : Finite (ψ '' s) := (s.finite_toSet.image ψ).to_subtype
  have : FiniteDimensional (FractionRing R) L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨y, -, rfl⟩; exact (hi y).tower_top)
  have hm : ∀ y, ψ y ∈ L := fun y => by
    have hy : y ∈ Submodule.span R (s : Set A) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [Algebra.smul_def, map_mul, hψ]; exact mul_mem (L.algebraMap_mem _) hy
  obtain ⟨f₁, f₂, f₃, f₄, -⟩ := integralClosure_finite_local_of_isAdicComplete R h₄ L
  have : IsScalarTower R L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : integralClosure R L →+* F := (algebraMap L F).comp (algebraMap _ L)
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let a : A →+* integralClosure R L := (ψ.codRestrict L hm).codRestrict (integralClosure R L) fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R L F) Subtype.val_injective).1 (hi y)
  have ha : a.comp (algebraMap R A) = algebraMap R _ := RingHom.ext fun r => hj (hψ r)
  refine ⟨integralClosure R L, inferInstance, inferInstance, f₂, (IsFractionRing.lift (g := j) hj).toAlgebra, a,
    ⟨f₃, inferInstance, f₄, CompleteFiniteExtension.isAdicComplete_of_finite_local R _⟩, ?_,
    fun y => IsFractionRing.lift_algebraMap (g := j) hj _⟩
  rw [ha]
  exact ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.map_maximalIdeal_le_maximal (R := R) _ _ inferInstance
end GlobalTheory.FinitePartGeneric
