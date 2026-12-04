-- Prove2me | solution 1 for GlobalTheory.IntTate.small_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:15.517262+00:00
-- url     : https://prove2.me/submissions/3af921e2-36a3-4791-91f7-ff1a8b27fa90

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_22.hex_b9.Thm_GlobalTheory_IntTate_map_emb
import Theorems.hex_31.hex_dc.Thm_GlobalTheory_IntTate_norm_gal
import Theorems.hex_ec.hex_01.Thm_GlobalTheory_IntTate_norm_chi_pow
import Theorems.hex_3c.hex_75.Thm_GaloisNormAlt_Bridge_RingBasics_norm_gal
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.IntTate
theorem _root_.solution (j : ℕ) (H : Subgroup (PadicAlgCl l ≃ₐ[W] PadicAlgCl l)) (hH : Small j H) (α : PadicAlgCl l) :
    Small j (H ⊓ MulAction.stabilizer _ α) := by
  classical
  obtain ⟨C, hC⟩ := hH
  have hint : IsIntegral W α := Algebra.IsIntegral.isIntegral α
  have hfin : (MulAction.orbit H α).Finite := by
    refine ((minpoly W α).rootSet_finite (PadicAlgCl l)).subset ?_
    rintro _ ⟨σ, rfl⟩
    rw [mem_rootSet_of_ne (minpoly.ne_zero hint)]
    change aeval ((σ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l) α) _ = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  haveI : Fintype (MulAction.orbit H α) := hfin.fintype
  have hτ : ∀ t : MulAction.orbit H α, ∃ τ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l, τ ∈ H ∧ τ α = t := by
    rintro ⟨_, σ, rfl⟩
    exact ⟨σ, σ.2, rfl⟩
  choose τ hτH hτ using hτ
  set c : (PadicAlgCl l ≃ₐ[W] PadicAlgCl l) → PadicAlgCl l := fun σ => emb l (chi W σ ^ j) with hc
  have cm : ∀ σ σ', c (σ * σ') = c σ * c σ' := fun σ σ' => by simp only [hc, map_mul, mul_pow]
  have c1 : ∀ σ, ‖c σ‖ = 1 := fun σ => norm_chi_pow σ j
  have cf : ∀ σ σ' : PadicAlgCl l ≃ₐ[W] PadicAlgCl l, σ (c σ') = c σ' := fun σ σ' => map_emb σ _
  have key : ∀ P : (PadicAlgCl l)[X], ∃ D : ℝ, ∀ (x : PadicAlgCl l) (ε : ℝ),
      (∀ σ ∈ H ⊓ MulAction.stabilizer _ α, ‖σ x - c σ * x‖ ≤ ε) →
      ‖∑ t : MulAction.orbit H α, P.eval (t : PadicAlgCl l) * (c (τ t)⁻¹ * τ t x)‖ ≤ D * ε := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨D, hD⟩ := hP
      obtain ⟨E, hE⟩ := hQ
      refine ⟨D + E, fun x ε h => ?_⟩
      simp only [eval_add, add_mul, Finset.sum_add_distrib]
      exact (norm_add_le _ _).trans (add_le_add (hD x ε h) (hE x ε h))
    | monomial k a =>
      refine ⟨‖a‖ * (C * (Fintype.card (MulAction.orbit H α) * ‖α‖ ^ k)), fun x ε h => ?_⟩
      simp only [eval_monomial, mul_assoc, ← Finset.mul_sum]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (hC _ _ fun σ hσ => ?_) (norm_nonneg _)
      change ‖_ - c σ * _‖ ≤ _
      rw [map_sum, Finset.mul_sum, ← Equiv.sum_comp (MulAction.toPerm (⟨σ, hσ⟩ : H))
        (fun t : MulAction.orbit H α => c σ * ((t : PadicAlgCl l) ^ k * (c (τ t)⁻¹ * τ t x))),
        ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_
      set t' : MulAction.orbit H α := MulAction.toPerm (⟨σ, hσ⟩ : H) t with ht'
      have e1 : (t' : PadicAlgCl l) = σ t := rfl
      have hh : (τ t')⁻¹ * σ * τ t ∈ H ⊓ MulAction.stabilizer _ α := by
        refine ⟨H.mul_mem (H.mul_mem (H.inv_mem (hτH _)) hσ) (hτH _), ?_⟩
        change (τ t').symm (σ (τ t α)) = α
        rw [hτ, ← e1, ← hτ t', AlgEquiv.symm_apply_apply]
      have h2 := h _ hh
      have e2 : τ t' (((τ t')⁻¹ * σ * τ t) x) = σ (τ t x) := (τ t').apply_symm_apply _
      have e3 : c (τ t)⁻¹ * c ((τ t')⁻¹ * σ * τ t) = c σ * c (τ t')⁻¹ := by
        have : c (τ t)⁻¹ * c (τ t) = 1 := by rw [← cm, inv_mul_cancel]; simp [hc]
        rw [cm, cm]
        linear_combination (c σ * c (τ t')⁻¹) * this
      have e4 : σ ((t : PadicAlgCl l) ^ k * (c (τ t)⁻¹ * τ t x)) - c σ * ((t' : PadicAlgCl l) ^ k * (c (τ t')⁻¹ * τ t' x))
          = (t' : PadicAlgCl l) ^ k * (c (τ t)⁻¹ * τ t' (((τ t')⁻¹ * σ * τ t) x - c ((τ t')⁻¹ * σ * τ t) * x)) := by
        rw [map_sub, e2, map_mul, map_mul, map_mul, map_pow, cf, cf, ← e1]
        linear_combination ((t' : PadicAlgCl l) ^ k * τ t' x) * e3
      rw [e4, norm_mul, norm_mul, c1, one_mul, norm_gal, norm_pow, ← hτ t', norm_gal]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  let t₀ : MulAction.orbit H α := ⟨α, MulAction.mem_orbit_self α⟩
  obtain ⟨D, hD⟩ := key (∏ t ∈ Finset.univ.erase t₀, (X - Polynomial.C (t : PadicAlgCl l)))
  have hne : (∏ t ∈ Finset.univ.erase t₀, (X - Polynomial.C (t : PadicAlgCl l))).eval (t₀ : PadicAlgCl l) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => Finset.ne_of_mem_erase ht (Subtype.ext e.symm)
  refine ⟨D / ‖(∏ t ∈ Finset.univ.erase t₀, (X - Polynomial.C (t : PadicAlgCl l))).eval (t₀ : PadicAlgCl l)‖, fun x ε h => ?_⟩
  have := hD x ε h
  rw [Finset.sum_eq_single t₀, norm_mul, norm_mul, c1, one_mul, norm_gal] at this
  · rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hne), mul_comm]
    exact this
  · intro t _ ht
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩) (by simp), zero_mul]
  · simp
end GlobalTheory.IntTate
