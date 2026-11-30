-- Prove2me | solution 1 for PI.OmLocU.Red.trOnto_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:55:19.360135+00:00
-- url     : https://prove2.me/submissions/0ef7ff94-bcf8-4f9d-b8a0-a67f64798454

import Mathlib
import Definitions.hex_a1.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfSp
import Definitions.hex_d6.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HRSumSmulRight
import Definitions.hex_b6.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_TrOntoHolds
import Theorems.hex_7e.hex_1b.Thm_PI_OmLocU_Red_sigQ_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3a.hex_5d.Thm_P2M_PI_OmLocU_Red_inclR_alg__88c986b3a87a
import Theorems.hex_3b.hex_0b.Thm_P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
import Theorems.hex_92.hex_cc.Thm_PI_OmLocU_Orb_gen_mem
import Theorems.hex_06.hex_a6.Thm_PI_OmLocU_Orb_oSub
import Theorems.hex_29.hex_31.Thm_PI_OmLocU_Red_fix_int
import Theorems.hex_6f.hex_7b.Thm_PI_OmLocU_Red_sigQ_alg
import Theorems.hex_5d.hex_fb.Thm_PI_OmLocU_Red_sigQ_mk
import Theorems.hex_54.hex_8a.Thm_PI_OmLocU_Red_sigR_incl
import Theorems.hex_dd.hex_9f.Thm_PI_OmLocU_Red_sigR_sc
import Theorems.hex_20.hex_fb.Thm_PI_OmLocU_Red_sig_sig
import Theorems.hex_14.hex_ab.Thm_PI_OmLocU_Red_thetaSpan_holds
import Theorems.hex_c1.hex_49.Thm_PI_OmLocU_Red_theta_exists
import Theorems.hex_2c.hex_11.Thm_PI_OmLocU_Red_theta_indep
import Theorems.hex_33.hex_d2.Thm_PI_OmLocU_oev_add
import Theorems.hex_eb.hex_d1.Thm_PI_OmLocU_sc_mul_mem_oEv
import Theorems.hex_d2.hex_c2.Thm_PI_OmLocU_sigR_sc
import Theorems.hex_f0.hex_d9.Thm_PI_VolStabSW_v_iO_le
import Theorems.hex_b1.hex_c0.Thm_PI_VolStabSW_v_iO_lt_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution (hstd : StdHyp σ J ψ) : TrOnto σ v := by
  intro hun s hs hfix
  obtain ⟨θ, h3, h4⟩ := theta_exists σ v hstd.1
  have hsp := thetaSpan_holds σ J ψ v hstd hun θ h4
  have hind := theta_indep σ v hstd.1 θ h3
  set iθ : Fv F v ⊗[F] E := inclR (F := F) (Fv F v) (θ : E) with hiθ
  have hss : sigO σ (sigO σ θ) = θ := RingOfIntegers.ext (by simp only [sigO_coe]; exact sig_sig σ hstd.1 _)
  obtain ⟨t, ht⟩ := fix_int σ hstd.1 (θ + sigO σ θ) (by rw [map_add, hss, add_comm])
  have hσθ : sigO σ θ = algebraMap (𝓞 F) (𝓞 E) t - θ := by rw [ht]; ring
  have hinc : ∀ a : 𝓞 F, inclR (F := F) (Fv F v) ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) =
      sc (E := E) v (iO v a) := fun a => inclR_alg' v (a : F)
  have hsiθ : sigR (Fv F v) σ iθ = sc (E := E) v (iO v t) - iθ := by
    have e1 := congrArg (fun y : 𝓞 E => inclR (F := F) (Fv F v) (y : E)) hσθ
    simp only [AddSubgroupClass.coe_sub, map_sub, hinc, sigO_coe] at e1
    rw [hiθ, sigR_incl]
    exact e1
  have htr : ∀ a b : Fv F v, (sc (E := E) v a + sc (E := E) v b * iθ) +
      sigR (Fv F v) σ (sc (E := E) v a + sc (E := E) v b * iθ) = sc (E := E) v (2 * a + b * iO v t) := by
    intro a b
    rw [map_add, map_mul, sigR_sc, sigR_sc, hsiθ]
    simp only [sc_eq', map_add, map_mul, map_ofNat]
    ring
  obtain ⟨s0, s1, hs01⟩ := hsp s hs
  have hs1 : (s1 : Fv F v) = 0 := by
    have h := htr s0 s1
    rw [← hs01, hfix] at h
    have h' := hind (2 * s0 + s1 * iO v t - 2 * s0) (0 - 2 * s1) (by
      rw [hs01] at h
      simp only [sc_eq', map_add, map_mul, map_sub, map_ofNat, map_zero] at h ⊢
      linear_combination (-1 : Fv F v ⊗[F] E) * h)
    have h2 : (2 : Fv F v) ≠ 0 := by
      have : (2 : Fv F v) = algebraMap F (Fv F v) 2 := by rw [map_ofNat]
      rw [this]; exact (map_ne_zero _).2 two_ne_zero
    have := h'.2
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left h2
  have hmemO : ∀ a b : Fv F v, Valued.v a ≤ 1 → Valued.v b ≤ 1 →
      sc (E := E) v a + sc (E := E) v b * iθ ∈ OEv (E := E) v := fun a b ha hb =>
    Orb.oev_add v (by simpa using sc_mul_mem_oEv v ha (Orb.oSub (E := E) v).1)
      (sc_mul_mem_oEv v hb (Orb.gen_mem v θ))
  have hs' : s = sc (E := E) v (s0 : Fv F v) := by rw [hs01, hs1]; simp [sc_eq']
  have hs0 : Valued.v (s0 : Fv F v) ≤ 1 := s0.2
  by_cases h2 : (2 : 𝓞 F) ∈ v.asIdeal
  ·
    have htv : ¬ t ∈ v.asIdeal := by
      intro htin
      apply sigQ_ne σ J ψ v hstd hun
      have h2Q : (2 : QE (E := E) v) = 0 := by
        have : (2 : QE (E := E) v) = Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) 2) := by
          rw [map_ofNat, map_ofNat]
        rw [this, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ h2
      have htQ : Ideal.Quotient.mk (IE (E := E) v) (algebraMap (𝓞 F) (𝓞 E) t) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ htin)
      have hθf : sigQ σ v (Ideal.Quotient.mk (IE (E := E) v) θ) = Ideal.Quotient.mk (IE (E := E) v) θ := by
        rw [sigQ_mk, hσθ, map_sub, htQ, zero_sub]
        linear_combination (-(Ideal.Quotient.mk (IE (E := E) v) θ)) * h2Q
      refine RingHom.ext fun q => ?_
      obtain ⟨a0, a1, rfl⟩ := h4 q
      rw [map_add, map_mul, sigQ_alg, sigQ_alg, hθf]
      rfl
    have hvt : Valued.v (iO v t) = 1 := le_antisymm (v_iO_le v t)
      (not_lt.1 fun hlt => htv ((v_iO_lt_iff v t).1 hlt))
    have ht0 : iO v t ≠ 0 := fun h0 => by rw [h0, map_zero] at hvt; exact zero_ne_one hvt
    refine ⟨sc (E := E) v 0 + sc (E := E) v ((s0 : Fv F v) * (iO v t)⁻¹) * iθ,
      hmemO _ _ (by simp) (by rw [map_mul, map_inv₀, hvt, inv_one, mul_one]; exact hs0), ?_⟩
    rw [htr, hs']
    congr 1
    field_simp
    ring
  · have hv2 : Valued.v (iO v 2) = 1 := le_antisymm (v_iO_le v 2)
      (not_lt.1 fun hlt => h2 ((v_iO_lt_iff v 2).1 hlt))
    have hi2 : iO v 2 = (2 : Fv F v) := by
      show algebraMap F (Fv F v) (algebraMap (𝓞 F) F 2) = 2
      rw [map_ofNat, map_ofNat]
    rw [hi2] at hv2
    have h20 : (2 : Fv F v) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv2; exact zero_ne_one hv2
    refine ⟨sc (E := E) v ((s0 : Fv F v) * 2⁻¹) + sc (E := E) v 0 * iθ,
      hmemO _ _ (by rw [map_mul, map_inv₀, hv2, inv_one, mul_one]; exact hs0) (by simp), ?_⟩
    rw [htr, hs']
    congr 1
    field_simp
    ring
end PI.OmLocU.Red
