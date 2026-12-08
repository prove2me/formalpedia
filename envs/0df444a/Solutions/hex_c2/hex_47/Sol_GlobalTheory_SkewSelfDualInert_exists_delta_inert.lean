-- Prove2me | solution 1 for GlobalTheory.SkewSelfDualInert.exists_delta_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:35:29.835875+00:00
-- url     : https://prove2.me/submissions/e2af0cab-cb14-4f69-8d02-5af4b2d8c163

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_SkewSelfDualInert_exists_local_generator
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_SkewSelfDualInert_exists_smul_unit_at_inert
import Theorems.hex_41.hex_26.Thm_GlobalTheory_SkewSelfDualInert_exists_mem_span_not_mem_of_inert
import Theorems.hex_46.hex_52.Thm_GlobalTheory_SkewSelfDualInert_differentIdeal_eq_map_of_unramified
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_SkewSelfDualInert_traceDual_iff_mul_different
import Theorems.hex_0a.hex_97.Thm_Formalism_FrobeniusOrbits_Eta_split_or_inert
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_Frames_exists_local_generator
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_IdealIdele_exists_local_generator
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_14.hex_62.Thm_GlobalTheory_KFinLoc_split_or_inert
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cf.hex_b8.Thm_GlobalTheory_LPositivity_split_or_inert
import Theorems.hex_eb.hex_8b.Thm_GlobalTheory_LatVac_exists_integer_add_conj_eq_one_of_isGood
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_51.hex_2c.Thm_GlobalTheory_PicAffineSpace_exists_local_generator
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors
namespace GlobalTheory.SkewSelfDualInert
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
    ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ ∧ ∃ m : 𝓞 F, m ∉ v.asIdeal ∧
      (∀ z : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * z))) →
        IsIntegral ℤ (((algebraMap (𝓞 F) (𝓞 E) m : 𝓞 E) : E) * δ * z)) ∧
      ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * (((algebraMap (𝓞 F) (𝓞 E) m : 𝓞 E) : E) / δ))) := by
  intro F E _ _ _ _ _ σ B hB v hv
  obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum (𝓞 E), Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal = w.asIdeal := by
    rcases GlobalTheory.KFinLoc.split_or_inert F E σ B hB v with h | h
    · exact (hv.false h.some).elim
    · exact h
  have hco : ∀ a : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) = algebraMap F E (a : F) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F E]; rfl
  obtain ⟨θ, hθ⟩ := GlobalTheory.LatVac.exists_integer_add_conj_eq_one_of_isGood σ B hB
  set δ₁ : 𝓞 E := 2 * θ - 1 with hδ₁
  have hδ₁E : (δ₁ : E) = 2 * (θ : E) - 1 := by
    show algebraMap (𝓞 E) E (2 * θ - 1) = _
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hδ₁σ : σ (δ₁ : E) = -(δ₁ : E) := by
    rw [hδ₁E, map_sub, map_mul, map_ofNat, map_one]; linear_combination 2 * hθ
  have hδ₁0 : δ₁ ≠ 0 := by
    intro h0
    have h1 : (θ : E) = algebraMap ℚ E (1 / 2) := by
      have : (δ₁ : E) = 0 := by rw [h0]; rfl
      rw [hδ₁E] at this
      rw [map_div₀, map_one, map_ofNat]; linear_combination this / 2
    have h2 : IsIntegral ℤ (algebraMap ℚ E (1 / 2)) := h1 ▸ θ.isIntegral_coe
    rw [isIntegral_algebraMap_iff (algebraMap ℚ E).injective, IsIntegrallyClosed.isIntegral_iff] at h2
    obtain ⟨y, hy⟩ := h2
    have : (2 : ℚ) * (y : ℚ) = 1 := by rw [eq_intCast] at hy; rw [hy]; norm_num
    have : (2 * y : ℤ) = 1 := by exact_mod_cast this
    omega
  obtain ⟨f, hf0, u, hu, huw⟩ := exists_smul_unit_at_inert F E v w hw δ₁ hδ₁0
  obtain ⟨s₂, hs₂, hs₂u⟩ := exists_mem_span_not_mem_of_inert F E v w hw u huw
  have hd := differentIdeal_eq_map_of_unramified F E hB.unram
  obtain ⟨g, hg, hg0, s, hs, hsg⟩ := exists_local_generator (𝓞 F) (differentIdeal ℤ (𝓞 F)) v.asIdeal
    differentIdeal_ne_bot v.isPrime.ne_top
  have hu0 : u ≠ 0 := fun h => huw (h ▸ zero_mem _)
  have hgE : ((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) ≠ 0 := by
    rw [hco]; exact (map_ne_zero _).2 (by exact_mod_cast hg0)
  have huE : (u : E) ≠ 0 := by exact_mod_cast hu0
  refine ⟨((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) * u, mul_ne_zero hgE huE, ?_, s * s₂, ?_, ?_, ?_⟩
  · rw [map_mul, hco, AlgHom.commutes, hu, map_mul, AlgHom.commutes, hδ₁σ]; ring
  · intro h
    rcases v.isPrime.mem_or_mem h with h | h
    · exact hs h
    · exact hs₂ h
  · intro z hz
    have hdm : algebraMap (𝓞 F) (𝓞 E) (s * s₂) * (algebraMap (𝓞 F) (𝓞 E) g * u) ∈ differentIdeal ℤ (𝓞 E) := by
      rw [hd]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hg))
    have := (traceDual_iff_mul_different E z).1 hz _ hdm
    convert this using 2
    push_cast; ring
  · refine (traceDual_iff_mul_different E _).2 fun d hdd => ?_
    have hsd : algebraMap (𝓞 F) (𝓞 E) s * d ∈ Ideal.span {algebraMap (𝓞 F) (𝓞 E) g} := by
      have hle : Ideal.span {s} * differentIdeal ℤ (𝓞 F) ≤ Ideal.span {g} := by
        refine Ideal.mul_le.2 fun a ha b hb => ?_
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hsg b hb)
      have := Ideal.map_mono (f := algebraMap (𝓞 F) (𝓞 E)) hle
      rw [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at this
      exact this (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hd ▸ hdd))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hsd
    obtain ⟨t₂, ht₂⟩ := Ideal.mem_span_singleton'.1 hs₂u
    have e1 : ((algebraMap (𝓞 F) (𝓞 E) s : 𝓞 E) : E) * d = (t : E) * ((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) := by
      exact_mod_cast ht.symm
    have e2 : ((algebraMap (𝓞 F) (𝓞 E) s₂ : 𝓞 E) : E) = (t₂ : E) * u := by exact_mod_cast ht₂.symm
    have : (d : E) * (((algebraMap (𝓞 F) (𝓞 E) (s * s₂) : 𝓞 E) : E) / (((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) * u))
        = ((t * t₂ : 𝓞 E) : E) := by
      rw [map_mul]; push_cast
      rw [show (d : E) * (((algebraMap (𝓞 F) (𝓞 E) s : 𝓞 E) : E) * ((algebraMap (𝓞 F) (𝓞 E) s₂ : 𝓞 E) : E) /
        (((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) * u)) = (((algebraMap (𝓞 F) (𝓞 E) s : 𝓞 E) : E) * d) *
          ((algebraMap (𝓞 F) (𝓞 E) s₂ : 𝓞 E) : E) / (((algebraMap (𝓞 F) (𝓞 E) g : 𝓞 E) : E) * u) by ring,
        e1, e2]
      field_simp
    rw [this]; exact (t * t₂).isIntegral_coe
end GlobalTheory.SkewSelfDualInert
