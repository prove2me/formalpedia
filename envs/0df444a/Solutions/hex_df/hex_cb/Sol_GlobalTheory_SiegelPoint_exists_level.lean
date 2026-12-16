-- Prove2me | solution 1 for GlobalTheory.SiegelPoint.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:33:28.989411+00:00
-- url     : https://prove2.me/submissions/58b68fe5-c051-424c-b844-73bf1e63fe86

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_b8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmFamilyFiniteUnramifiedOverSiegelFamily
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfCommonGenericFibre
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRing
import Definitions.hex_70.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliExistenceAndModuliScheme
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnramifiedQuasiFiniteOfTangent
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexPrimeMemNonunits
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBaseChangeModel
import Theorems.hex_5b.hex_7b.Thm_GlobalTheory_SiegelPoint_ptCond_explicit
import Theorems.hex_4e.hex_a4.Thm_GlobalTheory_SiegelPoint_dvd_similitude
import Theorems.hex_4d.hex_59.Thm_GlobalTheory_SiegelPoint_secCond_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FrameCmp_exists_spMap
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_LevCover_datum_free
import Theorems.hex_5e.hex_f8.Thm_GlobalTheory_LevCover_exists_coprime_zpow
import Theorems.hex_d3.hex_54.Thm_GlobalTheory_LevCover_exists_finite_mod
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_LevCover_exists_idem
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_58.hex_72.Thm_GlobalTheory_LevelGroup_exists_finite_mod
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_51.hex_83.Thm_GlobalTheory_Reg_CellChart_exists_spMap
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_SqZero_exists_spMap
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_06.hex_95.Thm_GlobalTheory_TorsionSections_exists_section_secCond
import Theorems.hex_ca.hex_98.Thm_GlobalTheory_TorsionSections_map_fnOn_spMap
import Theorems.hex_7a.hex_40.Thm_GlobalTheory_TorsionSections_zpow_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_29.hex_85.Thm_GlobalTheory_ZM_OpenFamily_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_ZM_UnivProp_exists_spMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPoint
open GlobalTheory.LevCover GlobalTheory.TorsionSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B F : Type} [CommRing B] [Field F] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.SiegelPoint
theorem _root_.solution (hL : Out.Laws) [IsLocallyNoetherian S] (o : Obj D l b s) (sF : S ⟶ Sp F) {z : Fˣ}
    (hz : IsPrimitiveRoot z l.M) {n m : ℕ} (hnm : l.M = n * m) :
    ∃ lev : D.La → (𝟙_ (Over S) ⟶ o.t.G), (∀ a c, lev (a + c) = lev a * lev c) ∧ (∀ a, lev a ^ n = 1) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S) (δ : F →+* k), x ≫ sF = spMap δ → ∀ a c,
        Out.WeilIs o.t.G o.t.PP.L n (toUnit (Over.mk x) ≫ lev a) (toUnit _ ≫ lev c)
          (unitOn ((Units.map δ.toMonoidHom z ^ m) ^ D.EF a c)) := by
  have hM := M_pos l
  have hn : 0 < n := Nat.pos_of_mul_pos_right (hnm ▸ hM)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (hnm ▸ hM)
  obtain ⟨e, he, he'⟩ := LevCover.exists_idem l
  obtain ⟨_, _⟩ := datum_free D
  obtain ⟨κ, _, q, hq⟩ := exists_finite_mod D.La hM
  let rep : Set.range q → D.La := fun c => c.2.choose
  have hrep : ∀ a, ∃ j d, a = rep j + l.M • d := fun a =>
    ⟨⟨q a, a, rfl⟩, hq _ _ (⟨a, rfl⟩ : q a ∈ Set.range q).choose_spec⟩
  choose σ hσ using exists_section_secCond hL o sF hz he he' hrep
  have h0 : ∀ a a', SecCond o sF z e (H.bar (1 - e)) rep a a' _ (σ a a') := fun a a' =>
    (hσ a a' _ _).2 (by rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])
  obtain ⟨t, ht⟩ : ∃ t, e * (1 - e) = l.M * t := by
    have : (1 - e) * e ∈ Ideal.span {(l.M : 𝓞 E)} := l.prod ▸ Ideal.mul_mem_mul he' he
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 this
    exact ⟨t, by rw [mul_comm e, ht]⟩
  have hf : ∀ x c, D.EF x (H.bar (1 - e) • c) = D.EF ((1 - e) • x) c := fun x c => (D.adj _ _ _).symm
  refine ⟨fun a => σ a a ^ m, fun a c => ?_, fun a => ?_, fun k _ _ x δ hδ a c => ?_⟩
  · have h := (hσ _ _ _ _).1 (secCond_mul hL (h0 a a) (h0 c c))
    rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at h
    beta_reduce
    rw [← h, mul_pow]
  · rw [← pow_mul, mul_comm, ← hnm]
    exact (h0 a a).1
  obtain ⟨β, hβ⟩ := exists_spMap (x ≫ s)
  obtain ⟨-, I, -, -, hI⟩ := o.geom k x β hβ
  have hw : IsPrimitiveRoot (Units.map δ.toMonoidHom z) l.M := hz.map_of_injective (Units.map_injective δ.injective)
  obtain ⟨v, -, hv⟩ := exists_coprime_zpow hM (I.ζ_prim _ hM) hw
  have hf' : H.bar (1 - e) ∈ Mc l := Ideal.mem_map_of_mem _ he'
  have val : ∀ a, toUnit (Over.mk x) ≫ σ a a = I.ev l.M (e • a + (1 - e) • v • a) := fun a => by
    have h := ptCond_explicit I hM hv ht hf rep a a
    refine ((hσ _ _ _ _).1 ⟨h.1, ?_, fun j => ?_⟩).symm
    · rw [hI _ (Submodule.smul_mem_smul he Submodule.mem_top)]
      exact h.2.1
    · rw [hI _ (Submodule.smul_mem_smul hf' Submodule.mem_top)]
      refine (congrArg (Out.WeilIs o.t.G o.t.PP.L l.M _ _) ?_).mpr (h.2.2 j)
      show Units.map (fnOn (x ≫ sF)).toMonoidHom _ = _
      rw [hδ, map_fnOn_spMap, map_zpow]
  have val' : ∀ a, toUnit (Over.mk x) ≫ σ a a ^ m = I.ev n (e • a + (1 - e) • v • a) := fun a => by
    rw [MonObj.comp_pow, val, hnm, I.tower n m hn hm]
  have h := I.isom n hn (e • a + (1 - e) • v • a) (e • c + (1 - e) • v • c)
  have e1 : (Units.map δ.toMonoidHom z ^ m) ^ D.EF a c =
      I.ζ n ^ D.EF (e • a + (1 - e) • v • a) (e • c + (1 - e) • v • c) := by
    have e0 : (I.ζ l.M ^ v) ^ m = I.ζ n ^ v := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm v, zpow_mul, zpow_natCast, hnm, I.ζ_pow n m hn hm]
    rw [hv, e0, ← zpow_mul, eq_comm, zpow_congr (I.ζ_prim n hn)]
    exact (Int.natCast_dvd_natCast.2 ⟨m, hnm⟩).trans (dvd_similitude l he he' v a c)
  rw [val', val', e1]
  exact h
end GlobalTheory.SiegelPoint
