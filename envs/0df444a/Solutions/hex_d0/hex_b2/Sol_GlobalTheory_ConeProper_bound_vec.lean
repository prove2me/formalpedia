-- Prove2me | solution 1 for GlobalTheory.ConeProper.bound_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:02:44.95532+00:00
-- url     : https://prove2.me/submissions/5d1c63d8-4d61-4fc2-bd4c-0ba63f0ca8ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecond
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_ConeProper_piInf_vec_eq_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_31.hex_58.Thm_GlobalTheory_ArchUniq_Coord_coordI_add
import Theorems.hex_90.hex_48.Thm_GlobalTheory_ArchUniq_Coord_coordI_smul
import Theorems.hex_44.hex_b2.Thm_GlobalTheory_ArchUniq_Coord_isPairing_trP
import Theorems.hex_c5.hex_f2.Thm_GlobalTheory_ConeCoords_coord_eq_zero
import Theorems.hex_a5.hex_6d.Thm_GlobalTheory_ConeCoords_exists_fin_bound
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_ConeCoords_ne_zero_of_form
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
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
open GlobalTheory GlobalTheory.ConeProper
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ConeCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}
namespace GlobalTheory.ConeProper
theorem _root_.solution (hS : W.IsSkew σ B r' s') (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (M : Model σ X W) :
    ∃ (m : ℕ) (y : Fin m → Fin n → AE F E) (K : ℝ), 0 ≤ K ∧ ∀ (z : Fin n → AE F E) (i : Fin n) (w : InfinitePlace F),
      ‖piInf (B.emb w) (z i)‖ ≤
        K * ∑ j, |omega (trP F (Fin n × Fin d)) (coordI M (Matrix.vecMulVec z (incV F H'.y)))
          (coordI M (Matrix.vecMulVec (y j) (incV F H'.x)))| := by
  let g : (Fin n → AE F E) →
      ((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)) ×
      (Fin n × InfinitePlace F → ℂ) :=
    fun z => (coordI M (Matrix.vecMulVec z (incV F H'.y)), fun q => piInf (B.emb q.2) (z q.1))
  have gs : ∀ (c : ℝ) a, g (realAd F c • a) = c • g a := by
    intro c a
    refine Prod.ext ?_ (funext fun q => ?_)
    · change coordI M (Matrix.vecMulVec (realAd F c • a) _) = c • coordI M (Matrix.vecMulVec a _)
      rw [Matrix.smul_vecMulVec, coordI_smul]
    · change piInf (B.emb q.2) (realAd F c • a q.1) = c • piInf (B.emb q.2) (a q.1)
      rw [GlobalTheory.RealScalar.piInf_realAd_smul, Complex.real_smul]
  let S : Submodule ℝ (((Fin n × Fin d → mixedEmbedding.mixedSpace F) × (Fin n × Fin d → mixedEmbedding.mixedSpace F)) ×
      (Fin n × InfinitePlace F → ℂ)) :=
    { carrier := Set.range g
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, Prod.ext ?_ (funext fun q => ?_)⟩
        · change coordI M (Matrix.vecMulVec (a + b) _) =
            coordI M (Matrix.vecMulVec a _) + coordI M (Matrix.vecMulVec b _)
          rw [Matrix.add_vecMulVec, coordI_add]
        · exact map_add (piInf (B.emb q.2)) (a q.1) (b q.1)
      zero_mem' := ⟨realAd F 0 • 0, by rw [gs, zero_smul]⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨_, gs c a⟩ }
  obtain ⟨m, y, K, hK0, hK⟩ := exists_fin_bound S
    (fun y : Fin n → AE F E => (omegaL (isPairing_trP (F := F) (Fin n × Fin d))
      (coordI M (Matrix.vecMulVec y (incV F H'.x)))).comp (LinearMap.fst ℝ _ _)) (by
      rintro _ ⟨a, rfl⟩ h
      have h1 : coordI M (Matrix.vecMulVec a (incV F H'.y)) = 0 := coord_eq_zero hS hA M _ fun y => h y
      exact Prod.ext h1 (funext fun q => piInf_vec_eq_zero M (ne_zero_of_form hA.xy).2 a h1 _ _))
  refine ⟨m, y, K, hK0, fun z i w => ?_⟩
  exact ((norm_le_pi_norm (g z).2 (i, w)).trans (norm_snd_le (g z))).trans (hK (g z) ⟨z, rfl⟩)
end GlobalTheory.ConeProper
