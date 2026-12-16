-- Prove2me | solution 1 for GlobalTheory.KSplitIdent.exists_quot_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:11.133236+00:00
-- url     : https://prove2.me/submissions/166ff28c-9584-49d7-95e0-40e830b8dee0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteMapsSplitPlace
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguezStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzeroStatement
import Definitions.hex_1d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunctionStatement
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_3e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIso
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_KSplitInd_mapA_mem_indSp
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_KSplit_IsSmU_div
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_KSplit_indSp_irreducible
import Theorems.hex_1d.hex_d0.Thm_GlobalTheory_KSplit_indicator_intM_mem_SB
import Theorems.hex_39.hex_1d.Thm_GlobalTheory_KSplit_mapA_add
import Theorems.hex_d1.hex_48.Thm_GlobalTheory_KSplit_mapA_ne_zero
import Theorems.hex_f9.hex_da.Thm_GlobalTheory_KSplit_mapA_omA_left
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_KSplit_mapA_omA_right
import Theorems.hex_bb.hex_b2.Thm_GlobalTheory_KSplit_mapA_smul
import Theorems.hex_c9.hex_54.Thm_GlobalTheory_KSplit_map_eq_top
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_T_shell_sum_equivariant_nonzero
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_T_unramified_character_normalized_equivariant_functional
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSplitIdent
open Filter Topology Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.PRep GlobalTheory.ThetaGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a d : ℕ}
namespace GlobalTheory.KSplitIdent
theorem _root_.solution (HB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (a a' : ℕ) {α β : kˣ →* ℂˣ} (hα : IsSmU α)
    (hβ : IsSmU β) {ϖ : kˣ} (hϖ : IsUnif ϖ) {e : ℕ} (he : CondLE ϖ e (α / β)) :
    ∃ q : SB (Matrix (Fin a) (Fin (a + a')) k) →ₗ[ℂ] indSp a a' α β, IsQuot (α / β) β q ∧
      ∀ h Φ g, (q (repS (α / β) β (1, h) Φ) : GL (Fin (a + a')) k → ℂ) g = (q Φ : GL (Fin (a + a')) k → ℂ) (g * h) := by
  obtain ⟨l, hl, hl0⟩ : ∃ l : (Matrix (Fin a) (Fin a) k → ℂ) → ℂ, IsEqv (α / β) (((a + a' : ℕ) : ℂ) / 2) l ∧
      ∃ φ ∈ SB _, l φ ≠ 0 := by
    by_cases hu : IsUnram (α / β)
    · obtain ⟨l, hl, hl1⟩ := GlobalTheory.T.unramified_character_normalized_equivariant_functional k a _ (((a + a' : ℕ) : ℂ) / 2) (hα.div hβ) hu
      exact ⟨l, hl, _, indicator_intM_mem_SB, hl1 ▸ one_ne_zero⟩
    · borelize k
      exact ⟨_, GlobalTheory.T.shell_sum_equivariant_nonzero k ϖ a e _ (((a + a' : ℕ) : ℂ) / 2) hϖ (hα.div hβ) hu he⟩
  have hI := GlobalTheory.KSplit.indSp_irreducible HB k a a' α β hα hβ
  let q : SB (Matrix (Fin a) (Fin (a + a')) k) →ₗ[ℂ] indSp a a' α β :=
    { toFun := fun Φ => ⟨mapA a' l (α / β) β Φ, GlobalTheory.KSplitInd.mapA_mem_indSp k a a' α β l hβ hl _ Φ.2⟩
      map_add' := fun Φ Φ' => Subtype.ext (mapA_add hl Φ.2 Φ'.2)
      map_smul' := fun c Φ => Subtype.ext (mapA_smul hl c Φ.2) }
  have tr : ∀ h Φ g, (q (repS (α / β) β (1, h) Φ) : GL (Fin (a + a')) k → ℂ) g =
      (q Φ : GL (Fin (a + a')) k → ℂ) (g * h) := fun h Φ g => mapA_omA_right l _ h g
  have ne : ∃ Φ, q Φ ≠ 0 := by
    obtain ⟨Φ, hΦ, h0⟩ := mapA_ne_zero (a' := a') (ν := α / β) (β := β) hl0
    exact ⟨⟨Φ, hΦ⟩, fun h => h0 (congrFun (congrArg Subtype.val h) 1)⟩
  have onto : Function.Surjective q := by
    obtain ⟨Φ, h0⟩ := ne
    rw [← LinearMap.range_eq_top, ← Submodule.map_top]
    exact map_eq_top ⊤ _ hI q (fun φ _ x => ⟨_, trivial, funext (tr x φ)⟩) ⟨Φ, trivial, h0⟩
  refine ⟨q, ⟨onto, fun g Φ => Subtype.ext (mapA_omA_left hl g Φ.2), fun h Φ H => ?_, ?_, fun N hN => ?_⟩, tr⟩
  · refine Subtype.ext (funext fun g => ?_)
    rw [tr, H]
    rfl
  · obtain ⟨Φ, h0⟩ := ne
    exact ⟨⟨_, _, h0⟩⟩
  · rcases hI (Submodule.map (indSp a a' α β).subtype N) (Submodule.map_subtype_le _ _) (by
      rintro _ ⟨f, hf, rfl⟩ x
      obtain ⟨Φ, rfl⟩ := onto f
      exact ⟨_, hN x Φ hf, funext (tr x Φ)⟩) with h | h
    · exact Or.inl (Submodule.map_injective_of_injective (indSp a a' α β).injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    · exact Or.inr (Submodule.map_injective_of_injective (indSp a a' α β).injective_subtype
        (h.trans (Submodule.map_subtype_top _).symm))
end GlobalTheory.KSplitIdent
