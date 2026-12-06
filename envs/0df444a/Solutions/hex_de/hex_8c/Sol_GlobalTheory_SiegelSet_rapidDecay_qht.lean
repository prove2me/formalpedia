-- Prove2me | solution 1 for GlobalTheory.SiegelSet.rapidDecay_qht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:32:07.702249+00:00
-- url     : https://prove2.me/submissions/b8a932be-16de-489c-982d-9c438613dee2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowth
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_32.hex_bf.Thm_GlobalTheory_SiegelSet_exists_cover
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cf.hex_97.Thm_GlobalTheory_SiegelSet_ug_eq_hr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.SiegelSet
namespace GlobalTheory.SiegelSet
theorem _root_.solution : GlobalTheory.Published.SiegelSetUnitary → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (c₀ : E), c₀ ≠ 0 → IsHermND σ (c₀ • J.map σ) →
    ∀ (φ : UA σ J → ℂ) (φ' : GAd σ (c₀ • J.map σ) → ℂ), (∀ (g : UA σ J) (g' : GAd σ (c₀ • J.map σ)), g.1 = g'.1 → φ' g' = φ g) →
    GlobalTheory.SiegelSet.IsSmoothModerate σ (c₀ • J.map σ) φ' → GlobalTheory.SiegelSet.IsCuspidal σ (c₀ • J.map σ) φ' →
    ∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖φ h‖ * (qht h : ℝ) ^ N ≤ C := by
  intro hP F E _ _ _ _ _ σ hCM n J c₀ hc₀ hJ' φ φ' hφ hsm hcusp N
  obtain ⟨S, -, hcov, -, -, hφS⟩ := exists_cover (J := c₀ • J.map σ) hP hCM hJ'
  obtain ⟨C, hC⟩ := (hφS φ' hsm hcusp N).1
  refine ⟨C, fun h => ?_⟩
  have heq : UG (cA σ) (incM F J) = HR (AF F) σ (c₀ • J.map σ) := ug_eq_hr (sigma_sigma hCM) hc₀
  let g' : GAd σ (c₀ • J.map σ) := ⟨h.1, heq.le h.2⟩
  obtain ⟨γ, hγ, s, hs, hgs⟩ := hcov g'
  have h1 : φ h = φ' s := by
    rw [← hφ h g' rfl, hgs, hsm.left γ hγ s]
  obtain ⟨u, -, hu⟩ := hγ
  let δ : UA σ J := ⟨(γ⁻¹).1, heq.ge (γ⁻¹).2⟩
  have hδ : δ ∈ ratU σ J := by
    show (γ⁻¹).1 ∈ (Matrix.GeneralLinearGroup.map (n := Fin n) (inclR (F := F) (E := E) (AF F))).range
    refine ⟨u⁻¹, ?_⟩
    rw [map_inv]
    show _ = (γ.1)⁻¹
    exact congrArg (·⁻¹) hu
  have h2 : (δ * h).1 = s.1 := by
    show (γ⁻¹).1 * h.1 = s.1
    have : h.1 = (γ * s).1 := congrArg Subtype.val hgs
    rw [this]
    exact inv_mul_cancel_left γ.1 s.1
  have h3 : qht h ≤ height σ (c₀ • J.map σ) s := by
    refine (ciInf_le (OrderBot.bddBelow _) ⟨δ, hδ⟩).trans (le_of_eq ?_)
    show heightGL F (δ * h).1 = heightGL F ((matHom (AF F) σ (c₀ • J.map σ)) s)
    rw [h2]; rfl
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 h3) N)
    (norm_nonneg _)) (hC s hs)
end GlobalTheory.SiegelSet
