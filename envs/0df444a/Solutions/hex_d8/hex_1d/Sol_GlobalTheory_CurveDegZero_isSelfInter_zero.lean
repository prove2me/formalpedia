-- Prove2me | solution 1 for GlobalTheory.CurveDegZero.isSelfInter_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:10:56.062593+00:00
-- url     : https://prove2.me/submissions/7b4d73dd-f15c-44c4-96c0-65da74608ba2

import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_9e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightZeroSelfIntersection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_24.hex_35.Thm_GlobalTheory_IsArithVar_of_isClosedImmersion
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_a2.hex_79.Thm_GlobalTheory_Published_CycleHeights_existsUnique
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_Published_CycleHeights_height_pull
import Theorems.hex_13.hex_2a.Thm_GlobalTheory_Published_residueDegree_of_isClosedImmersion
import Theorems.hex_93.hex_57.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_iff_finite
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_de.hex_5d.Thm_GlobalTheory_SmallSecHeight_numberField
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_ae.hex_12.Thm_GlobalTheory_exists_isClosedImmersion_genericPoint
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HermLB GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CurveDegZero
namespace GlobalTheory.CurveDegZero
theorem _root_.solution : GlobalTheory.Published.CycleHeights → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D →
    ∀ (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'] (ρ : X ⟶ Sp k') (hρ : ρ ≫ spMap (algebraMap k k') = p)
    (M : HermLB (spMap (algebraMap k k'))), IsArithVar (spMap (algebraMap k k')) 0 →
    ∀ (h : X → ℝ) (x : X), (M.pull ρ hρ).IsArithHeight h → ArInt.IsAlgPt x → h x = 0 → M.IsSelfInter 0 := by
  intro H k _ X p D hX k' _ _ _ ρ hρ M hk' h x hh hx hx0
  have := hX.isIntegral
  obtain ⟨W, j, _, _, rfl⟩ := exists_isClosedImmersion_genericPoint x
  have hc1 : CharZero (X.residueField (j (genericPoint W))) := hx.1
  have hcW : CharZero (W.residueField (genericPoint W)) :=
    (RingHom.charZero_iff (j.residueFieldMap (genericPoint W)).hom.injective).1 hc1
  have hc : CharZero Γ(W, ⊤) := (W.Γevaluation (genericPoint W)).hom.charZero
  have hr : Set.range j = closure {j (genericPoint W)} := by
    have h₁ := (genericPoint_spec W).image j.continuous
    rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq] at h₁
    exact h₁.def.symm
  have hd : topologicalKrullDim W = ((0 : ℕ) + 1 : ℕ) :=
    (topologicalKrullDim_eq_of_isEmbedding j.isClosedEmbedding.isEmbedding hr).symm.trans hx.2
  have hW : IsArithVar (j ≫ p) 0 := hX.of_isClosedImmersion j hc hd
  have hgen : ρ (j (genericPoint W)) = genericPoint (Sp k') :=
    SmallSecHeight.eq_genericPoint hk' (ρ.residueFieldMap (j (genericPoint W))).hom.charZero
  have hd' : topologicalKrullDim (closure ({ρ (j (genericPoint W))} : Set (Sp k'))) = ((0 : ℕ) + 1 : ℕ) := by
    rw [hgen, (genericPoint_spec (Sp k')).def]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph).trans hk'.dim_eq
  have hNF : NumberField (W.residueField (genericPoint W)) := SmallSecHeight.numberField hW hcW
  have hm : ρ.residueDegree (j (genericPoint W)) ≠ 0 := by
    have e : (j ≫ ρ).residueDegree (genericPoint W) = ρ.residueDegree (j (genericPoint W)) := by
      rw [GlobalTheory.CurveDegreesCompare.residueDegree_comp, GlobalTheory.Published.residueDegree_of_isClosedImmersion j, mul_one]
    rw [← e, PullbackFinitePoint.residueDegree_ne_zero_iff_finite]
    have : CharZero ((Sp k').residueField ((j ≫ ρ) (genericPoint W))) :=
      ((j ≫ ρ).residueFieldMap (genericPoint W)).hom.charZero
    letI := ((j ≫ ρ).residueFieldMap (genericPoint W)).hom.toAlgebra
    change Module.Finite _ _
    exact Module.Finite.of_restrictScalars_finite ℚ _ _
  obtain ⟨h₀, hh₀, -⟩ := H.existsUnique hk' M
  have e := H.height_pull hk' hX ρ hρ hh₀ hh j hc hd hd' hm
  rw [hx0, eq_comm, mul_eq_zero] at e
  refine ⟨h₀, hh₀, ?_⟩
  rw [← hgen]
  exact e.resolve_left (by exact_mod_cast hm)
end GlobalTheory.CurveDegZero
