-- Prove2me | solution 1 for GlobalTheory.ConeCoords.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:31.134194+00:00
-- url     : https://prove2.me/submissions/f800a696-9023-4a07-abfe-323d59babde8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Theorems.hex_a5.hex_6d.Thm_GlobalTheory_ConeCoords_exists_fin_bound
import Theorems.hex_c5.hex_f2.Thm_GlobalTheory_ConeCoords_coord_eq_zero
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_ConeCoords_ne_zero_of_form
import Theorems.hex_67.hex_31.Thm_GlobalTheory_ConeCoords_piInf_eq_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_31.hex_58.Thm_GlobalTheory_ArchUniq_Coord_coordI_add
import Theorems.hex_90.hex_48.Thm_GlobalTheory_ArchUniq_Coord_coordI_smul
import Theorems.hex_44.hex_b2.Thm_GlobalTheory_ArchUniq_Coord_isPairing_trP
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_03.hex_46.Thm_GlobalTheory_RealScalar_piInf_realAd_smul
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeCoords
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}
namespace GlobalTheory.ConeCoords
theorem _root_.solution (hS : W.IsSkew σ B r' s') (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (M : Model σ X W) {x : Fin n → E}
    (hx : ∃ i, x i ≠ 0) :
    ∃ (m : ℕ) (y : Fin m → Fin n → AE F E) (K : ℝ), ∀ a : AE F E,
      1 + ‖coordI M (a • Matrix.vecMulVec (incV F x) (incV F H'.y))‖ + ∑ w, ‖piInf (B.emb w) a‖ ≤
        K * (1 + ∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (a • Matrix.vecMulVec (incV F x) (incV F H'.y)))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))|) := by
  set u₀ := Matrix.vecMulVec (incV F x) (incV F H'.y) with hu₀
  let g : AE F E → ((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)) ×
      (InfinitePlace F → ℂ) := fun a => (coordI M (a • u₀), fun w => piInf (B.emb w) a)
  have gs : ∀ (c : ℝ) a, g (realAd F c • a) = c • g a := by
    intro c a
    refine Prod.ext ?_ (funext fun w => ?_)
    · change coordI M ((realAd F c • a) • u₀) = c • coordI M (a • u₀)
      rw [smul_assoc, coordI_smul]
    · change piInf (B.emb w) (realAd F c • a) = c • piInf (B.emb w) a
      rw [GlobalTheory.RealScalar.piInf_realAd_smul, Complex.real_smul]
  let S : Submodule ℝ (((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)) ×
      (InfinitePlace F → ℂ)) :=
    { carrier := Set.range g
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, Prod.ext ?_ (funext fun w => ?_)⟩
        · change coordI M ((a + b) • u₀) = coordI M (a • u₀) + coordI M (b • u₀)
          rw [add_smul, coordI_add]
        · exact map_add (piInf (B.emb w)) a b
      zero_mem' := ⟨realAd F 0 • 0, by rw [gs, zero_smul]⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨_, gs c a⟩ }
  obtain ⟨m, y, K, hK0, hK⟩ := exists_fin_bound S
    (fun y : Fin n → AE F E => (omegaL (isPairing_trP (F := F) (Fin n × Fin d))
      (coordI M (Matrix.vecMulVec y (incV F H'.x)))).comp (LinearMap.fst ℝ _ _)) (by
      rintro _ ⟨a, rfl⟩ h
      have e : a • u₀ = Matrix.vecMulVec (a • incV F x) (incV F H'.y) := by rw [Matrix.smul_vecMulVec]
      have h1 : coordI M (a • u₀) = 0 := by
        rw [e]
        refine coord_eq_zero hS hA M _ fun y => ?_
        rw [← e]
        exact h y
      exact Prod.ext h1 (funext fun w => piInf_eq_zero M hx (ne_zero_of_form hA.xy).2 a h1 _))
  refine ⟨m, y, 1 + (1 + Fintype.card (InfinitePlace F)) * K, fun a => ?_⟩
  have h1 := hK (g a) ⟨a, rfl⟩
  change ‖g a‖ ≤ K * ∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (a • u₀))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))| at h1
  have h2 : ‖coordI M (a • u₀)‖ ≤ ‖g a‖ := norm_fst_le (g a)
  have h3 : ∑ w, ‖piInf (B.emb w) a‖ ≤ Fintype.card (InfinitePlace F) * ‖g a‖ := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun w => ‖piInf (B.emb w) a‖) ‖g a‖
      fun w _ => (norm_le_pi_norm (g a).2 w).trans (norm_snd_le (g a))
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have h4 : 0 ≤ ∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (a • u₀))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  generalize (∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (a • u₀))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))|) = t at h1 h4 ⊢
  have h5 : (0 : ℝ) ≤ Fintype.card (InfinitePlace F) := Nat.cast_nonneg _
  generalize (Fintype.card (InfinitePlace F) : ℝ) = c at h3 h5 ⊢
  have h6 : (1 + c) * ‖g a‖ ≤ (1 + c) * (K * t) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h7 : 0 ≤ (1 + c) * K := mul_nonneg (by linarith) hK0
  nlinarith
end GlobalTheory.ConeCoords
