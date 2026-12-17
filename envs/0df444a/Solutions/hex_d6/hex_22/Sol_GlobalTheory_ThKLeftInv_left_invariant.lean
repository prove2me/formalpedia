-- Prove2me | solution 1 for GlobalTheory.ThKLeftInv.left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:47:06.489543+00:00
-- url     : https://prove2.me/submissions/20478c69-cf6a-4adb-9db3-90b533b5bf91

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_7c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicTheta
import Theorems.hex_56.hex_6c.Thm_GlobalTheory_ThKLeftInv_polMatch_mem_schA
import Theorems.hex_a4.hex_89.Thm_GlobalTheory_ThKLeftInv_integral_rat
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cf.hex_97.Thm_GlobalTheory_SiegelSet_ug_eq_hr
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_72.hex_f4.Thm_GlobalTheory_T_theta_basic_properties
import Theorems.hex_56.hex_ee.Thm_GlobalTheory_ThK_Inhab_pairV
import Theorems.hex_04.hex_61.Thm_P2M_GlobalTheory_ThK_Inhab_pairV__320446c4615b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThKLeftInv
namespace GlobalTheory.ThKLeftInv
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 → 1 ≤ G.p →
    ∀ c : ℂ, ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' →
    ∀ c₀ : E, c₀ ≠ 0 → ∀ φ' : GAd σ (c₀ • G.W.J.map σ) → ℂ,
      (∀ (g : UA σ G.W.J) (g' : GAd σ (c₀ • G.W.J.map σ)), g.1 = g'.1 → φ' g' = G.M.I om Φ g - c * G.M'.I om' Φ' g) →
      ∀ γ ∈ ratPts σ (c₀ • G.W.J.map σ), ∀ g, φ' (γ * g) = φ' g := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hm _ _ c Φ Φ' _ hpm c₀ hc₀ φ' hφ' γ hγ g
  have hT := hm.triple
  have hS := polMatch_mem_schA hT hpm
  have hTB := GlobalTheory.T.theta_basic_properties hKP.base
  have k1 := (hTB F E σ B _ _ _ _ G.M _ _ om _ _ _ _ (GlobalTheory.ThK.Inhab.pairV hT)).1 Φ hS.1
  have k2 := (hTB F E σ B _ _ _ _ G.M' _ _ om' _ _ _ _ (GlobalTheory.ThK.Inhab.pairV' hT)).1 Φ' hS.2
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.SiegelSet.sigma_sigma hT.base.cm
  have eq := GlobalTheory.SiegelSet.ug_eq_hr (F := F) (J := G.W.J) hσ hc₀
  have mem : ∀ x : GAd σ (c₀ • G.W.J.map σ), x.1 ∈ UG (cA σ) (incM F G.W.J) := fun x => by
    have h2 : x.1 ∈ HR (AF F) σ (c₀ • G.W.J.map σ) := x.2
    exact (SetLike.ext_iff.mp eq x.1).mpr h2
  let g₀ : UA σ G.W.J := ⟨g.1, mem g⟩
  let γ₀ : UA σ G.W.J := ⟨γ.1, mem γ⟩
  have hγ₀ : γ₀ ∈ ratU σ G.W.J := by
    have h1 : γ.1 ∈ HFin (AF F) σ (c₀ • G.W.J.map σ) := hγ
    obtain ⟨u, -, hu⟩ := Subgroup.mem_map.mp h1
    exact Subgroup.mem_subgroupOf.mpr ⟨u, hu⟩
  rw [hφ' (γ₀ * g₀) (γ * g) rfl, hφ' g₀ g rfl, integral_rat G.M om Φ k1.2.1 γ₀ hγ₀ g₀,
    integral_rat G.M' om' Φ' k2.2.1 γ₀ hγ₀ g₀]
end GlobalTheory.ThKLeftInv
