-- Prove2me | solution 1 for GlobalTheory.ConeA.coneA_nonZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:41:00.966706+00:00
-- url     : https://prove2.me/submissions/671a5ad6-ce4b-4d39-ade9-7c3f23842143

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_01.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleSeesawConfigurationStatement
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThirdStatement
import Definitions.hex_d5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactor
import Theorems.hex_fe.hex_1c.Thm_GlobalTheory_ConeA_I_smul
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_f0.hex_e9.Thm_GlobalTheory_T_exists_levi_element_skew_cm
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_T_nonzero_theta_pure_tensor
import Theorems.hex_64.hex_96.Thm_GlobalTheory_T_stabilizer_compact
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_T_theta_triple_seesaw_configuration
import Theorems.hex_85.hex_af.Thm_GlobalTheory_T_triple_transfer_along_config_a_third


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
open GlobalTheory GlobalTheory.ConeA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeA
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure → (∃ Φ₁ ∈ PolData B G₁.M, G₁.M.I om₁ Φ₁ ≠ 0) →
    ∃ Φ ∈ PolData B G.M, ∃ (h : UA σ G.W.J) (h₁ : UA σ G₁.W.J) (m : UA σ G.W.J), IsLevi (W₁ := G₁.W) H' 1 h₁ m ∧
      G₁.M.I om₁ (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) (om (1, h) Φ)) h₁ ≠ 0 := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' X om om' om₁ om₁' hC hT hT₁ e he K μK μ hK hμK hμ hΦ₁
  obtain ⟨f₁, -, φ₁, hSB₁, hcof₁, h₁, hne₁⟩ := GlobalTheory.T.nonzero_theta_pure_tensor hKP F E σ B b a' G₁ X om₁ om₁' hT₁ hΦ₁
  have hfin : {v | ¬ φ₁ v = G₁.M.vac v}.Finite := Filter.eventually_cofinite.1 hcof₁
  set T : Finset (Pl F) := X.T ∪ hfin.toFinset with hTdef
  have hXT : X.T ⊆ T := Finset.subset_union_left
  have hvac₁ : ∀ v ∉ T, φ₁ v = G₁.M.vac v := fun v hv => by
    by_contra hc
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc))
  obtain ⟨ei, ev, hei, hev, hloc⟩ := he.loc
  have hcpt : IsCompact (K : Set (UA σ G.V.J)) := GlobalTheory.T.stabilizer_compact hKP F E σ B (b + 2) G.V _ _ K hT.base hT.geo.hV hK
  obtain ⟨κ, hκ, hcone⟩ := GlobalTheory.T.theta_triple_seesaw_configuration hKP F E σ B b a' G G₁ H H' X om om' om₁ om₁' hC hT hT₁ e he ei ev hei hev hloc
    K μK μ hK hμK hμ
    (existsUnique_isNormK hcpt (evI F)).choose (exists_haar_idelesAt E (evI F)).choose
    (fun v => (existsUnique_isNormK hcpt (evFin F v)).choose) (fun v => (existsUnique_isNormE E v).choose)
    (existsUnique_isNormK hcpt (evI F)).choose_spec.1 (exists_haar_idelesAt E (evI F)).choose_spec
    (fun v => (existsUnique_isNormK hcpt (evFin F v)).choose_spec.1) (fun v => (existsUnique_isNormE E v).choose_spec.1) T hXT
  obtain ⟨f, hf, φ, hSB, hvac, hne⟩ := GlobalTheory.T.triple_transfer_along_config_a_third hKP F E σ B b a' G G₁ H H' X om om' om₁ om₁' hC hT hT₁ e he ei ev hei hev
    hloc K hK
    (existsUnique_isNormK hcpt (evI F)).choose (exists_haar_idelesAt E (evI F)).choose
    (fun v => (existsUnique_isNormK hcpt (evFin F v)).choose) (fun v => (existsUnique_isNormE E v).choose)
    (existsUnique_isNormK hcpt (evI F)).choose_spec.1 (exists_haar_idelesAt E (evI F)).choose_spec
    (fun v => (existsUnique_isNormK hcpt (evFin F v)).choose_spec.1) (fun v => (existsUnique_isNormE E v).choose_spec.1) T hXT
    f₁ φ₁ h₁ hSB₁ hvac₁ hne₁
  have hcofT : ∀ᶠ v in cofinite, φ v = G.M.vac v :=
    Filter.eventually_cofinite.2 ((T.finite_toSet).subset fun v hv => by
      by_contra hc
      exact hv (hvac v hc))
  obtain ⟨m, hm⟩ := GlobalTheory.T.exists_levi_element_skew_cm F E σ B _ _ G.W G₁.W H' 0 (b + 1) _ _ hT.base.cm hT.geo.hW hC.hH' h₁
  refine ⟨pure f φ, Submodule.subset_span ⟨f, hf, φ, hSB, hcofT, rfl⟩, 1, h₁, m, hm, ?_⟩
  have h11 : om (1, 1) = 1 := map_one om
  rw [h11, Module.End.one_apply, hcone f hf φ hSB hvac, I_smul]
  exact mul_ne_zero hκ hne
end GlobalTheory.ConeA
