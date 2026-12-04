-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.exists_units_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:17:34.826211+00:00
-- url     : https://prove2.me/submissions/46ad05a2-33d0-43b6-971c-9bd0d6d708a4

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_23.hex_ba.Thm_GlobalTheory_HkIntegral_PullScalar_exists_gen_of_rep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_24.hex_39.Thm_GlobalTheory_DvrModel_existsUnique_gen
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution (G : Over (Sp V)) [GrpObj G] (hG : IsSemiAbelian G) {A : Scheme.{0}} {d : A ⟶ G.left}
    {q : A ⟶ Sp K} (hK : IsPullback d q G.hom (spMap (algebraMap V K))) {eK : Sp K ⟶ A}
    (heK : eK ≫ d = spMap (algebraMap V K) ≫ η[G].left) {M : LB G.left} (hM : M.IsLB)
    {Λ : Type} (W : Λ → A.Opens) (hW : ∀ x, ∃ κ, x ∈ W κ)
    (v : M.ι → Λ → PtUnit A) (hv : ∀ i κ, Rep (d ⁻¹ᵁ M.U i ⊓ W κ) (v i κ))
    (ht : ∀ (y : A) i i' κ κ', d y ∈ M.U i → d y ∈ M.U i' → y ∈ W κ → y ∈ W κ' →
      v i κ _ (𝟙 A) y = gm d y _ (M.g i i') * v i' κ' _ (𝟙 A) y)
    (ρ : M.ι → PtUnit (Sp V)) (hρ : ∀ i, Rep (η[G].left ⁻¹ᵁ M.U i) (ρ i))
    (hc : ∀ (y : Sp K) i, d (eK y) ∈ M.U i → ∃ κ, eK y ∈ W κ ∧ v i κ _ eK y = ρ i _ (spMap (algebraMap V K)) y) :
    ∃ B : ∀ i, Γ(G.left, M.U i)ˣ, ∀ (Y : Scheme.{0}) (f : Y ⟶ A) (y : Y) i κ, d (f y) ∈ M.U i → f y ∈ W κ →
      gm (f ≫ d) y (M.U i) (B i) = v i κ Y f y := by
  have := hG.smooth
  have := hG.geomConnected
  have := grpObj_geometricallyIntegral_of_smooth _ G
  have hs := IsPullback.of_hasPullback G.hom (Spec.map (CommRingCat.ofHom (residue V)))
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral_of_geometricallyIntegral hs
  obtain ⟨r, hr, rv⟩ := exists_gen_of_rep hM d W hW v hv ht
  choose u hu using hρ
  let e : Sp V ⟶ G.left := η[G].left
  let ρ' : LB.Gen (M.pull e) := ⟨fun J => res (LB.wchart_le M _ J PUnit.unit) (u (J PUnit.unit))⟩
  obtain ⟨B, ⟨-, hB⟩, -⟩ := DvrModel.existsUnique_gen hK hs (e := e) (Over.w η[G]) heK hM r hr ρ' (by
    intro J J' _ _ hJ
    obtain rfl : J = J' := funext fun _ => hJ PUnit.unit PUnit.unit heK
    refine unit_ext fun y hy => ?_
    refine (gm_res _ y _ hy _).trans (Eq.trans ?_ (gm_res _ y _ hy _).symm)
    refine (gm_pullGen _ _ _ r _ (𝟙 _) y J hy.1).trans (Eq.trans ?_ (gm_pullGen _ _ _ ρ' _ (𝟙 _) y J hy.2).symm)
    have h₁ : d (eK y) ∈ M.U (J PUnit.unit) := Set.mem_iInter.1 hy.1 PUnit.unit
    have h₂ : e (spMap (algebraMap V K) y) ∈ M.U (J PUnit.unit) := Set.mem_iInter.1 hy.2 PUnit.unit
    obtain ⟨κ, hκ, hcκ⟩ := hc y _ h₁
    rw [Category.id_comp, Category.id_comp]
    exact (rv _ eK y _ κ h₁ hκ).trans (hcκ.trans ((hu _ _ _ y h₂).symm.trans
      (gm_res _ y _ (mem_pull.2 h₂) _).symm)))
  refine ⟨B.s, fun Y f y i κ h₁ h₂ => Eq.trans ?_ (rv Y f y i κ h₁ h₂)⟩
  rw [← hB]
  exact ((gm_res f y _ (mem_pull.2 h₁) _).trans (gm_pull f d y (M.U i) h₁ _)).symm
end GlobalTheory.HkIntegral.PullScalar
