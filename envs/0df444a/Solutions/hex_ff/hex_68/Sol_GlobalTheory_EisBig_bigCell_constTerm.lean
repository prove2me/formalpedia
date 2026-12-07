-- Prove2me | solution 1 for GlobalTheory.EisBig.bigCell_constTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:36.18195+00:00
-- url     : https://prove2.me/submissions/599777a9-5855-4c1d-abb1-6e4e1d3a595f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_1b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumnsStatement
import Definitions.hex_63.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizerStatement
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecompositionStatement
import Definitions.hex_f9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerTrivialStatement
import Definitions.hex_76.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerDoubleCosetStatement
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermFormula
import Theorems.hex_c4.hex_b1.Thm_GlobalTheory_EisBig_unfold_fd
import Theorems.hex_c4.hex_5a.Thm_GlobalTheory_EisBig_stabL_mul
import Theorems.hex_d0.hex_e9.Thm_GlobalTheory_EisBig_stabL_inv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_82.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_IsCompletedL_unique
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_12.hex_5d.Thm_GlobalTheory_T_bruhat_cell_rational_decomposition
import Theorems.hex_46.hex_22.Thm_GlobalTheory_T_exists_rational_point_swapping_first_columns
import Theorems.hex_2e.hex_73.Thm_GlobalTheory_T_height_invariant_under_stabilizer
import Theorems.hex_c8.hex_99.Thm_GlobalTheory_T_unipotent_stabilizer_double_coset
import Theorems.hex_e0.hex_54.Thm_GlobalTheory_T_unipotent_stabilizer_trivial
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ToricDenom_IsClassTerm_unique
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisBig
open GlobalTheory.EisCT
namespace GlobalTheory.EisBig
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ), HidaSetting σ J X Y L a h → EisensteinHyp σ J (col0 X) (col0 Y) h Eis c →
    ∀ T, GlobalTheory.EisCT.IsTransv σ J (col0 X) T → ∀ (μ : Measure (unipRad σ J (col0 X))) (𝓕 : Set (unipRad σ J (col0 X))), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J (col0 X))) 𝓕 μ → μ 𝓕 = 1 →
    ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ g : GAd σ J,
    IntegrableOn (fun u : unipRad σ J (col0 X) => GlobalTheory.EisCT.bigSum σ J (col0 X) T h s (u.1 * g)) 𝓕 μ ∧
    ∫ u in 𝓕, GlobalTheory.EisCT.bigSum σ J (col0 X) T h s (u.1 * g) ∂μ = c s * (h g : ℂ) ^ (-s + (((n : ℂ) - 1) / 2)) := by
  intro F E _ _ _ _ _ σ n J r X Y L a h Eis c hS hP T hT μ 𝓕 hμ h𝓕 h1 s hs g
  obtain ⟨hCM, hS2, hJ, hS4, hW, hS6, hS7⟩ := hS
  obtain ⟨w, hw, hwy⟩ := GlobalTheory.T.exists_rational_point_swapping_first_columns F E σ n J r X Y hCM hJ hW
  have huq : ∀ (γ : GAd σ J) (ν ν' : (ratPts σ J).subgroupOf (unipRad σ J (col0 X))),
      StabL σ J (col0 X) (w * ν.1.1 * γ⁻¹) → StabL σ J (col0 X) (w * ν'.1.1 * γ⁻¹) → ν = ν' := by
    intro γ ν ν' h1 h2
    have h3 := stabL_mul σ J (col0 X) h1 (stabL_inv σ J (col0 X) h2)
    have h4 : w * ν.1.1 * γ⁻¹ * (w * ν'.1.1 * γ⁻¹)⁻¹ = w * (ν.1.1 * ν'.1.1⁻¹) * w⁻¹ := by group
    rw [h4] at h3
    have := GlobalTheory.T.unipotent_stabilizer_trivial F E σ n J r X Y hCM hJ hW w hw hwy _ (mul_mem ν.1.2 (inv_mem ν'.1.2)) h3
    exact Subtype.ext (Subtype.ext (mul_inv_eq_one.1 this))
  have hex : ∀ t : bigSet σ J (col0 X) T, ∃ ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)),
      StabL σ J (col0 X) (w * ν.1.1 * t.1.1⁻¹) :=
    fun t => GlobalTheory.T.bruhat_cell_rational_decomposition F E σ n J r X Y hCM hJ hW w hw hwy t.1.1 t.1.2 t.2.2
  have hwν : ∀ ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)), w * ν.1.1 ∈ ratPts σ J := fun ν =>
    mul_mem hw (Subgroup.mem_subgroupOf.1 ν.2)
  have hrep : ∀ ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)),
      ∃ t : ratPts σ J, t ∈ T ∧ StabL σ J (col0 X) (w * ν.1.1 * t.1⁻¹) := fun ν =>
    (hT ⟨_, hwν ν⟩).exists
  let e : bigSet σ J (col0 X) T ≃ (ratPts σ J).subgroupOf (unipRad σ J (col0 X)) :=
    { toFun := fun t => (hex t).choose
      invFun := fun ν => ⟨(hrep ν).choose, (hrep ν).choose_spec.1,
        GlobalTheory.T.unipotent_stabilizer_double_coset F E σ n J r X Y hCM hJ hW w hw hwy _ ν.1.2 _ (hrep ν).choose_spec.2⟩
      left_inv := fun t => by
        apply Subtype.ext
        exact (hT ⟨_, hwν _⟩).unique (hrep _).choose_spec ⟨t.2.1, (hex t).choose_spec⟩
      right_inv := fun ν => huq _ _ _ (hex _).choose_spec (hrep ν).choose_spec.2 }
  have he : ∀ (t : bigSet σ J (col0 X) T) (v : GAd σ J), h (t.1.1 * v) = h (w * (e t).1.1 * v) := by
    intro t v
    have hp : w * (e t).1.1 * t.1.1⁻¹ ∈ ratPts σ J := mul_mem (hwν _) (inv_mem t.1.2)
    have := GlobalTheory.T.height_invariant_under_stabilizer F E σ n J r X Y L a h ⟨hCM, hS2, hJ, hS4, hW, hS6, hS7⟩ _ hp (hex t).choose_spec (t.1.1 * v)
    rw [← this]
    congr 1
    group
  obtain ⟨hint, heq⟩ := hP.2.1 w hw hwy μ 𝓕 hμ h𝓕 h1 s hs g
  set Φ : unipRad σ J (col0 X) → ℂ := fun u => (h (w * u.1 * g) : ℂ) ^ (s + ((n : ℂ) - 1) / 2) with hΦ
  have key : ∀ u : unipRad σ J (col0 X), bigSum σ J (col0 X) T h s (u.1 * g) =
      ∑' ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)), Φ (ν.1 * u) := by
    intro u
    unfold bigSum
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun ν => ?_
    unfold fs
    rw [hΦ, he (e.symm ν) (u.1 * g), e.apply_symm_apply]
    show (h (w * ν.1.1 * (u.1 * g)) : ℂ) ^ _ = (h (w * (ν.1.1 * u.1) * g) : ℂ) ^ _
    rw [mul_assoc, mul_assoc, mul_assoc]
  have hkey : (fun u : unipRad σ J (col0 X) => bigSum σ J (col0 X) T h s (u.1 * g)) =
      fun u => ∑' ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)), Φ (ν.1 * u) := funext key
  obtain ⟨i1, i2⟩ := unfold_fd _ μ 𝓕 h𝓕 Φ hint
  rw [hkey]
  exact ⟨i1, i2.trans heq⟩
end GlobalTheory.EisBig
