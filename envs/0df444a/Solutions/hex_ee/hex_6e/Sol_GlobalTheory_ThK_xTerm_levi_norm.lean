-- Prove2me | solution 1 for GlobalTheory.ThK.xTerm_levi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T14:06:18.609489+00:00
-- url     : https://prove2.me/submissions/4ba15274-4722-4761-b0b7-8c730d199c4e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescent
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_2c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermComplement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleAdaptedRestrictionStatement
import Definitions.hex_13.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBSecond
import Theorems.hex_57.hex_72.Thm_GlobalTheory_XTermLevi_resEtaPow_div
import Theorems.hex_7f.hex_aa.Thm_GlobalTheory_XTermLevi_resEtaPow_sub_two
import Theorems.hex_ae.hex_9a.Thm_GlobalTheory_XTermLevi_isHecke_div
import Theorems.hex_31.hex_2f.Thm_GlobalTheory_XTermLevi_thetaSum_smul
import Theorems.hex_f8.hex_45.Thm_GlobalTheory_XTermLevi_actAB_shiftA
import Theorems.hex_75.hex_22.Thm_GlobalTheory_XTermLevi_exists_levi_const
import Theorems.hex_5b.hex_cc.Thm_GlobalTheory_XTermLevi_reM_isGood
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_XTermLevi_reM_isWeil
import Theorems.hex_11.hex_8a.Thm_GlobalTheory_XTermLevi_reM_isEv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_CoinvIrr_std
import Theorems.hex_de.hex_6d.Thm_GlobalTheory_ConeTermCont_polData_le
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_b4.hex_b1.Thm_GlobalTheory_HermPlaneComplSig_isHerm_complement
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_66.hex_4e.Thm_GlobalTheory_T_pair_double_adapted_restriction
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_ThK_Check_isHecke_div
import Theorems.hex_8b.hex_03.Thm_GlobalTheory_WeilExGen_exists_isWeil
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.XTermLevi
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W) (e₂ : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F n₁ (a + b)), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂ → ∀ Φ ∈ PolData B G.M, ∀ h : UA σ G.W.J, ∃ (om₂ : Rep σ X₁ G₁.W) (χX χW : Chr F E) (r s r' s' : ℕ), IsPair B M₂ χX χW om₂ r s r' s' ∧ (a + b + 2 * min r s < 2 * n₁ ∨ min r s = 0) ∧ ∀ (l : (AE F E)ˣ) (g₀ : UA σ X₁.J) (m : UA σ G.V.J), IsLevi (W₁ := X₁) H₀ l g₀ m → ∀ k : UA σ G.V.J, ‖thetaSum F (e₂ (G.M.co.rho B.ψ (shiftA H₀ H' 1) (om (m * k, h) Φ)))‖ₑ = ENNReal.ofReal ((absE F E l : ℝ) ^ (((a + b : ℕ) : ℝ) / 2)) * ‖thetaSum F (om₂ (g₀, 1) (e₂ (G.M.co.rho B.ψ (shiftA H₀ H' l⁻¹) (om (k, h) Φ))))‖ₑ := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' cfg X om om' om₁ om₁' T T₁ V₂ n₁ X₁ H₀ j₀ j₁ M₂ e₂ hV₂ hH₀ hM₂ hev Φ hΦ h

  obtain ⟨hs1, hX₁⟩ := GlobalTheory.HermPlaneComplSig.isHerm_complement F E σ B a n₁ (reS G.V V₂) X₁ H₀ j₀ j₁ (a - G.p) G.p T.base hV₂ hH₀
  have hn : a = n₁ + 2 := hH₀.rank
  have hresX : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range X.β n₁ := by
    have := resEtaPow_sub_two T.chars.resβ (by omega)
    rwa [show a - 2 = n₁ by omega] at this
  obtain ⟨om₂, hom₂⟩ := GlobalTheory.WeilExGen.exists_isWeil hKP.base F E σ B T.base n₁ (a + b) X₁ G₁.W _ _ _ _ hX₁ T₁.geo.hW M₂ hM₂
    X.β (X.β / X.α) T.chars.heckeβ (isHecke_div T.chars.heckeβ T.chars.heckeα) hresX
    (resEtaPow_div T₁.chars.resβ T₁.chars.resα)
  have P₂ : IsPair B M₂ X.β (X.β / X.α) om₂ (a - G.p - 1) (G.p - 1) _ _ :=
    ⟨T.base, hX₁, T₁.geo.hW, hM₂, T.chars.heckeβ, isHecke_div T.chars.heckeβ T.chars.heckeα, hresX,
      resEtaPow_div T₁.chars.resβ T₁.chars.resα, hom₂⟩
  refine ⟨om₂, X.β, X.β / X.α, a - G.p - 1, G.p - 1, _, _, P₂, Or.inl ?_, ?_⟩
  · have h1 := T.geo.eBig
    have h2 := cfg.eq
    have h3 : min (a - G.p - 1) (G.p - 1) ≤ G.p - 1 := min_le_right _ _
    omega

  have P : IsPair B (reM G.M V₂) X.β (X.β / X.α) om (a - G.p) G.p _ _ :=
    ⟨T.base, hV₂, T.geo.hW, reM_isGood V₂ T.geo.hM, T.chars.heckeβ, isHecke_div T.chars.heckeβ T.chars.heckeα,
      T.chars.resβ, resEtaPow_div T.chars.resβ T.chars.resα, reM_isWeil V₂ T.weil⟩
  have hev' : IsEv B (reM G.M V₂) M₂ H₀.ι H'.ι (isoA H₀ H') e₂ := reM_isEv V₂ hev
  intro l g₀ m hL k
  have hS := T.weil.isUSplitting
  obtain ⟨c, hc0⟩ := exists_levi_const (X := reS G.V V₂) hKP.base P hH₀ cfg.hH' P₂ hev' (m := m) hL
  have hcn := GlobalTheory.T.pair_double_adapted_restriction hKP F E σ B a (a + (b + 2)) n₁ (a + b) (reS G.V V₂) G.W X₁ G₁.W (reM G.M V₂) X.β (X.β / X.α) om _ _ _ _ P H₀ H'
    j₀ j₁ a (a + b + 1) M₂ om₂ _ _ _ _ hH₀ cfg.hH' P₂ e₂ hev' l g₀ m hL c hc0
  have hc : ∀ Ψ ∈ schA F (Fin a × Fin (a + (b + 2))), e₂ (om (m, 1) Ψ) = c • om₂ (g₀, 1) (e₂ Ψ) :=
    fun Ψ hΨ => hc0 Ψ hΨ
  have hΨ : om (k, h) Φ ∈ schA F (Fin a × Fin (a + (b + 2))) :=
    hS.pres _ _ (GlobalTheory.ConeTermCont.polData_le B G.M T.geo.hM hΦ)
  have hΨ' := GlobalTheory.HeisSchA.rho_mem_schA G.M B.ψ T.base.std (shiftA H₀ H' l⁻¹) _ hΨ
  have h1 : om (m * k, h) Φ = om (m, 1) (om (k, h) Φ) := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul]
  have h2 : G.M.co.rho B.ψ (shiftA H₀ H' 1) (om (m, 1) (om (k, h) Φ)) =
      om (m, 1) (G.M.co.rho B.ψ (shiftA H₀ H' l⁻¹) (om (k, h) Φ)) := by
    rw [hS.impl (m, 1) _ _ hΨ, actAB_shiftA H₀ H' hL]
  rw [h1, h2, hc _ hΨ', thetaSum_smul, enorm_mul, ← ofReal_norm_eq_enorm c, hcn]
end GlobalTheory.ThK
