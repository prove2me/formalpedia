-- Prove2me | solution 1 for GlobalTheory.UnipHermCover.cocompact_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:04.08169+00:00
-- url     : https://prove2.me/submissions/4b7294cb-6717-4329-b55b-3ac7813d0906

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefin
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a0.hex_4d.Thm_GlobalTheory_UnipMassHerm_UG_smul
import Theorems.hex_2f.hex_c3.Thm_GlobalTheory_UnipMassHerm_exists_anti
import Theorems.hex_c6.hex_54.Thm_GlobalTheory_UnipMassHerm_form_smul_left
import Theorems.hex_c6.hex_d6.Thm_GlobalTheory_UnipMassHerm_form_smul_mat
import Theorems.hex_a4.hex_fa.Thm_GlobalTheory_UnipMassHerm_form_smul_right
import Theorems.hex_af.hex_be.Thm_GlobalTheory_UnipMass_cocompact
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_UnipMass_hA_incM_incV
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_UnipMass_unip_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open GlobalTheory.UnipMass
noncomputable section
open GlobalTheory GlobalTheory.UnipHermCover
namespace GlobalTheory.UnipHermCover
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n n₁ : ℕ) (V : Spc F E n) (H : Plane E n n₁), (∀ i j, σ (V.J j i) = V.J i j) → form σ V.J H.x H.x = 0 → form σ V.J H.y H.y = 0 → form σ V.J H.x H.y = 1 → (∀ u, form σ V.J (H.ι *ᵥ u) H.x = 0 ∧ form σ V.J (H.ι *ᵥ u) H.y = 0) → (∀ v : Fin n → E, ∃ (s t : E) (u : Fin n₁ → E), v = s • H.x + H.ι *ᵥ u + t • H.y) → ∃ K : Set (unip σ V H), IsCompact K ∧ ∀ g : unip σ V H, ∃ γ : (ratU σ V.J).subgroupOf (unip σ V H), γ • g ∈ K := by
  intro F E _ _ _ _ _ σ hcm n n₁ V H hherm hxx0 hyy0 hxy0 horth0 hspan
  have hσ : ∀ a, σ (σ a) = a := cm_conj_conj hcm
  obtain ⟨δ, hδ0, hδ⟩ := GlobalTheory.UnipMassHerm.exists_anti hcm
  let W' : Spc F E n := ⟨δ • V.J, V.L, V.θ, V.bas⟩
  let H'' : Plane E n n₁ := ⟨H.x, (-δ⁻¹) • H.y, H.ι, H.𝔟⟩
  have hform : ∀ v w, form σ W'.J v w = δ * form σ V.J v w := GlobalTheory.UnipMassHerm.form_smul_mat σ V.J δ
  have hσt : σ (-δ⁻¹) = δ⁻¹ := by rw [map_neg, map_inv₀, hδ, inv_neg, neg_neg]
  have hxx : form σ W'.J H''.x H''.x = 0 := by rw [hform]; show δ * form σ V.J H.x H.x = 0; rw [hxx0, mul_zero]
  have hyy : form σ W'.J H''.y H''.y = 0 := by
    rw [hform]; show δ * form σ V.J ((-δ⁻¹) • H.y) ((-δ⁻¹) • H.y) = 0
    rw [GlobalTheory.UnipMassHerm.form_smul_left, GlobalTheory.UnipMassHerm.form_smul_right, hyy0]; ring
  have hxy : form σ W'.J H''.x H''.y = 1 := by
    rw [hform]; show δ * form σ V.J H.x ((-δ⁻¹) • H.y) = 1
    rw [GlobalTheory.UnipMassHerm.form_smul_right, hxy0, hσt, mul_one, mul_inv_cancel₀ hδ0]
  have horth : ∀ u, form σ W'.J (H''.ι *ᵥ u) H''.x = 0 ∧ form σ W'.J (H''.ι *ᵥ u) H''.y = 0 := by
    intro u
    refine ⟨?_, ?_⟩
    · rw [hform]; show δ * form σ V.J (H.ι *ᵥ u) H.x = 0; rw [(horth0 u).1, mul_zero]
    · rw [hform]; show δ * form σ V.J (H.ι *ᵥ u) ((-δ⁻¹) • H.y) = 0
      rw [GlobalTheory.UnipMassHerm.form_smul_right, (horth0 u).2]; ring
  have hspan'' : ∀ v : Fin n → E, ∃ (s t : E) (u : Fin n₁ → E), v = s • H''.x + H''.ι *ᵥ u + t • H''.y := by
    intro v
    obtain ⟨s, t, u, hv⟩ := hspan v
    refine ⟨s, t * -δ, u, ?_⟩
    show v = s • H.x + H.ι *ᵥ u + (t * -δ) • (-δ⁻¹) • H.y
    rw [smul_smul, show t * -δ * -δ⁻¹ = t by field_simp, hv]
  have horthA : ∀ z, hA σ W'.J (incM F H''.ι *ᵥ z) (incV F H''.x) = 0 := by
    intro z
    rw [hA_incM_incV]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := (horth (Pi.single j 1)).1
    rw [Matrix.mulVec_single_one] at h1
    rw [show (fun i => H''.ι i j) = H''.ι.col j from rfl, h1, map_zero, mul_zero]
  have hyp : Hyp σ W' H'' := by
    refine ⟨hσ, fun i j => ?_, by rw [hA_incV, hxx, map_zero], horthA⟩
    show σ (δ * V.J j i) = -(δ * V.J i j)
    rw [map_mul, hδ, hherm]; ring
  obtain ⟨K', hK', hcov'⟩ := cocompact hyp hxx hyy hxy horth hspan''
  have hUG := GlobalTheory.UnipMassHerm.UG_smul (F := F) σ V.J hδ0
  let φ : UA σ W'.J →* UA σ V.J := Subgroup.inclusion hUG.le
  let φ' : UA σ V.J →* UA σ W'.J := Subgroup.inclusion hUG.ge
  have hmap : (unip σ W' H'').map φ ≤ unip σ V H := by
    rw [unip, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  have hmap' : (unip σ V H).map φ' ≤ unip σ W' H'' := by
    rw [unip, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  let Ψ : unip σ W' H'' → unip σ V H := fun g => ⟨φ g.1, hmap ⟨g.1, g.2, rfl⟩⟩
  have hΨ : Continuous Ψ :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _
  refine ⟨Ψ '' K', hK'.image hΨ, fun g => ?_⟩
  obtain ⟨γ', hγ'⟩ := hcov' ⟨φ' g.1, hmap' ⟨g.1, g.2, rfl⟩⟩
  refine ⟨⟨Ψ γ'.1, ?_⟩, ⟨_, hγ', ?_⟩⟩
  · exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.2
      (Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 γ'.2)))
  · exact unip_ext rfl
end GlobalTheory.UnipHermCover
