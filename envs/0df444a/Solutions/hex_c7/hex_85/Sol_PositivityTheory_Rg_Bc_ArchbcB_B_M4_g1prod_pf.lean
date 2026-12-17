-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.g1prod_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:50.881253+00:00
-- url     : https://prove2.me/submissions/0e54aadd-2287-4f24-9fe9-ffef192b4d45

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Theorems.hex_a3.hex_61.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_twCent_prod
import Theorems.hex_59.hex_3b.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_map_conj_prod_le
import Theorems.hex_1c.hex_1f.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_map_conj_prod_ge
import Theorems.hex_b2.hex_4b.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_cptPart_prod_le
import Theorems.hex_bb.hex_bd.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_cptPart_prod_ge
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G] [TopologicalSpace G]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution [IsTopologicalGroup G] [T2Space G] {G' : Type} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [T2Space G'] (θ : G →* G) (θ' : G' →* G') (K I : Subgroup G) (K' I' : Subgroup G')
    (δ : G) (δ' : G') (X : Set G) (X' : Set G') (p₀ : G) (p₀' : G') :
    (OneCoset θ I δ X p₀ → OneCoset θ' I' δ' X' p₀' →
      OneCoset (θ.prodMap θ') (I.prod I') (δ, δ') (X ×ˢ X') (p₀, p₀')) ∧
    (CentOK θ K I δ → CentOK θ' K' I' δ' → CentOK (θ.prodMap θ') (K.prod K') (I.prod I') (δ, δ')) := by
  unfold OneCoset CentOK
  have hcomp : ∀ p : G × G', p⁻¹ * (δ, δ') * (θ.prodMap θ') p = (p.1⁻¹ * δ * θ p.1, p.2⁻¹ * δ' * θ' p.2) :=
    fun p => rfl
  refine ⟨fun h h' => ⟨fun p => ?_, ?_⟩, fun h h' => ?_⟩
  · rw [hcomp, Set.mem_prod, h.1, h'.1, twCent_prod]
    constructor
    · rintro ⟨⟨z, hz, i, hi, e⟩, ⟨z', hz', i', hi', e'⟩⟩
      exact ⟨(z, z'), Subgroup.mem_prod.2 ⟨hz, hz'⟩, (i, i'), Subgroup.mem_prod.2 ⟨hi, hi'⟩, Prod.ext e e'⟩
    · rintro ⟨z, hz, i, hi, rfl⟩
      obtain ⟨hz1, hz2⟩ := Subgroup.mem_prod.1 hz
      obtain ⟨hi1, hi2⟩ := Subgroup.mem_prod.1 hi
      exact ⟨⟨z.1, hz1, i.1, hi1, rfl⟩, ⟨z.2, hz2, i.2, hi2, rfl⟩⟩
  · rw [twCent_prod]
    exact (cptPart_prod_le _ _).trans ((Subgroup.prod_mono h.2 h'.2).trans (map_conj_prod_le I I' p₀ p₀'))
  · rintro ⟨x1, x2⟩
    rw [twCent_prod]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hpT, hpK⟩ := Subgroup.mem_inf.1 hp
      obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hpT
      obtain ⟨k1, k2⟩ := Subgroup.mem_prod.1 (map_conj_prod_ge K K' x1 x2 hpK)
      exact cptPart_prod_ge _ _ (Subgroup.mem_prod.2
        ⟨(h x1).1 (Subgroup.mem_inf.2 ⟨h1, k1⟩), (h' x2).1 (Subgroup.mem_inf.2 ⟨h2, k2⟩)⟩)
    · have h1 : ((twCent θ δ ⊓ I.map (MulAut.conj x1).toMonoidHom).comap (MonoidHom.fst G G')).relIndex
          (cptPart ((twCent θ δ).prod (twCent θ' δ'))) ≠ 0 := by
        have := Subgroup.relIndex_comap_ne_zero (MonoidHom.fst G G') (h x1).2
        exact fun h0 => this (Subgroup.relIndex_eq_zero_of_le_right
          (fun p hp => (Subgroup.mem_prod.1 (cptPart_prod_le _ _ hp)).1) h0)
      have h2 : ((twCent θ' δ' ⊓ I'.map (MulAut.conj x2).toMonoidHom).comap (MonoidHom.snd G G')).relIndex
          (cptPart ((twCent θ δ).prod (twCent θ' δ'))) ≠ 0 := by
        have := Subgroup.relIndex_comap_ne_zero (MonoidHom.snd G G') (h' x2).2
        exact fun h0 => this (Subgroup.relIndex_eq_zero_of_le_right
          (fun p hp => (Subgroup.mem_prod.1 (cptPart_prod_le _ _ hp)).2) h0)
      have h12 : (((twCent θ δ ⊓ I.map (MulAut.conj x1).toMonoidHom).comap (MonoidHom.fst G G')) ⊓
          ((twCent θ' δ' ⊓ I'.map (MulAut.conj x2).toMonoidHom).comap (MonoidHom.snd G G'))).relIndex
          (cptPart ((twCent θ δ).prod (twCent θ' δ'))) ≠ 0 := by
        rw [← Subgroup.relIndex_inf_mul_relIndex]
        refine mul_ne_zero (fun h0 => h1 (Subgroup.relIndex_eq_zero_of_le_right inf_le_right h0)) h2
      refine fun h0 => h12 (Subgroup.relIndex_eq_zero_of_le_left ?_ h0)
      intro p hp
      obtain ⟨hp1, hp2⟩ := Subgroup.mem_inf.1 hp
      obtain ⟨a1, a2⟩ := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hp1)
      obtain ⟨b1, b2⟩ := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hp2)
      exact Subgroup.mem_inf.2 ⟨Subgroup.mem_prod.2 ⟨a1, b1⟩,
        map_conj_prod_le I I' x1 x2 (Subgroup.mem_prod.2 ⟨a2, b2⟩)⟩
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
