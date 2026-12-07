-- Prove2me | solution 2 for GlobalTheory.QLog.KLift.lift_quasiLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:45.404169+00:00
-- url     : https://prove2.me/submissions/3a54f366-6c2e-41ab-8f9f-63f163104990

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_9e.hex_33.Thm_GlobalTheory_QLog_KLift_map_formalGroupLawCoboundaryOne_eq
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_QLog_KLift_map_swap
import Theorems.hex_78.hex_47.Thm_GlobalTheory_QLog_KLift_swap_sub
import Theorems.hex_30.hex_c3.Thm_GlobalTheory_QLog_KLift_formalGroupLawCoboundaryTwo_sub
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_QLog_KLift_map_formalGroupLawCoboundaryTwo
import Theorems.hex_c5.hex_ae.Thm_GlobalTheory_QLog_KLift_constantCoeff_coboundaryOne_zero_of_constCoeff
import Theorems.hex_89.hex_5d.Thm_GlobalTheory_QLog_KLift_in_sub
import Theorems.hex_3e.hex_f9.Thm_GlobalTheory_QLog_KLift_in_add
import Theorems.hex_4f.hex_08.Thm_GlobalTheory_QLog_KLift_in_mono
import Theorems.hex_41.hex_44.Thm_GlobalTheory_QLog_KLift_in_map
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_QLog_KLift_dIn_sub
import Theorems.hex_29.hex_48.Thm_GlobalTheory_QLog_KLift_dIn_map
import Theorems.hex_76.hex_b3.Thm_GlobalTheory_QLog_KLift_ker_of_alg
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_QLog_KLift_kerQ
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_QLog_KLift_zero_of
import Theorems.hex_97.hex_a6.Thm_GlobalTheory_QLog_KLift_in_ker
import Theorems.hex_fe.hex_6f.Thm_GlobalTheory_QLog_KLift_lift_coeffs
import Theorems.hex_9b.hex_83.Thm_GlobalTheory_QLog_KLift_const_map
import Theorems.hex_a6.hex_32.Thm_GlobalTheory_QLog_KLift_formalGroupLawCoboundaryTwo_zero
import Theorems.hex_08.hex_a8.Thm_GlobalTheory_QLog_KLift_swap_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_e0.hex_48.Thm_GlobalTheory_CobSwap_swap_sub
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_HomogCob_hX
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_QLogDiff_in_add
import Theorems.hex_2c.hex_c3.Thm_GlobalTheory_QLog_dIn_subst_up
import Theorems.hex_f4.hex_28.Thm_GlobalTheory_SymCob_in_sub
import Theorems.hex_60.hex_91.Thm_GlobalTheory_T_divided_in_of_quasi_logarithm
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_formalGroupLawCoboundary_symmCocycle_mod
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_T_swap_sub_in_of_cob2_in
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
namespace GlobalTheory.QLog.KLift
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (C : Type) [CommRing C] [Algebra O C], IsFrame p C (RingHom.id O) → ∀ Θ : Q →+* C, (∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b)) → ∀ (g : MvPowerSeries (Fin d) C) (w : Fin d → B), QL (fun i => map θ (μ i)) ⊤ g → (∀ i, lin g i = algebraMap O C (θ (w i))) → ∃ f : MvPowerSeries (Fin d) Q, QL μ ⊤ f ∧ map Θ f = g ∧ ∀ i, lin f i = algebraMap B Q (w i) := by
  intro p _ B O Q _ _ _ _ θ F d μ hμ C _ _ G Θ hΘ g w hg hw
  have hμ' : IsLift (RingHom.id O) (fun i => map θ (μ i)) :=
    ⟨hμ.law.const, hμ.law.unit, hμ.law.comm, by simpa only [map_id, RingHom.id_apply] using hμ.law⟩
  have hgD : DIn (⊤ : Ideal O) g := GlobalTheory.T.divided_in_of_quasi_logarithm p O O C (RingHom.id O) G d _ hμ' ⊤ g hg
  obtain ⟨f₀, hf0c, hf0D, hf0Θ, hf0l⟩ := lift_coeffs F G hΘ g w hgD hg.1 hw
  have hμQ : ∀ i, constantCoeff (up Q μ i) = 0 := const_map _ μ hμ.const
  have hμC : ∀ i, constantCoeff (up C (fun i => map θ (μ i)) i) = 0 :=
    const_map _ _ (const_map θ μ hμ.const)
  have hΘμ : (fun i => map Θ (up Q μ i)) = up C (fun i => map θ (μ i)) := by
    have hc : Θ.comp (algebraMap B Q) = (algebraMap O C).comp θ := RingHom.ext hΘ
    funext i
    unfold up
    rw [← RingHom.comp_apply (map Θ), ← map_comp, ← RingHom.comp_apply (map (algebraMap O C)),
      ← map_comp, hc]
  set κ := cob1 (up Q μ) f₀ with hκ
  have hκΘ : map Θ κ = cob1 (up C (fun i => map θ (μ i))) g := by
    rw [hκ, map_formalGroupLawCoboundaryOne_eq Θ _ hμQ, hΘμ, hf0Θ]
  have hκD : DIn (⊤ : Ideal B) κ := by
    have hX : ∀ s : Fin d → Fin d ⊕ Fin d,
        (fun i => (X (s i) : MvPowerSeries (Fin d ⊕ Fin d) Q)) =
          up Q (fun i => (X (s i) : MvPowerSeries (Fin d ⊕ Fin d) B)) :=
      fun s => funext fun i => (map_X _ _).symm
    have h1 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀ μ hf0D hμ.const).1
    have h2 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀
      (fun i => (X (Sum.inl i) : MvPowerSeries (Fin d ⊕ Fin d) B)) hf0D
      (fun i => constantCoeff_X _)).1
    have h3 := (dIn_subst_up p B O Q θ F (Fin d) (Fin d ⊕ Fin d) ⊤ f₀
      (fun i => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) B)) hf0D
      (fun i => constantCoeff_X _)).1
    rw [← hX Sum.inl] at h2
    rw [← hX Sum.inr] at h3
    exact dIn_sub (dIn_sub h1 h2) h3
  have dec : ∀ α, ∃ b : B, Θ (coeff α κ) = algebraMap O C (θ b) := by
    intro α
    obtain ⟨o, -, e⟩ := hg.2.2 α
    obtain ⟨b, rfl⟩ := F.surj o
    exact ⟨b, by rw [← coeff_map, hκΘ, e]⟩
  choose b hb using dec
  let K : MvPowerSeries (Fin d ⊕ Fin d) B := fun α => if α = 0 then 0 else b α
  have hK : ∀ α, coeff α K = if α = 0 then 0 else b α := fun _ => rfl
  have hκ0 : constantCoeff κ = 0 := constantCoeff_coboundaryOne_zero_of_constCoeff _ hμQ f₀ hf0c
  set κ₁ := κ - map (algebraMap B Q) K with hκ1
  have hκ1Θ : map Θ κ₁ = 0 := by
    ext α
    rw [coeff_map, hκ1, map_sub, coeff_map, map_sub, hΘ, hK]
    split_ifs with h
    · subst h
      rw [coeff_zero_eq_constantCoeff_apply, hκ0]
      simp
    · rw [hb α, sub_self, map_zero]
  obtain ⟨hcob2, hsym⟩ := GlobalTheory.T.formalGroupLawCoboundary_symmCocycle_mod p B O Q θ F d μ hμ ⊤ f₀ hf0D
  have hD1 : DIn (RingHom.ker θ) κ₁ := by
    intro α i
    obtain ⟨c, -, e⟩ := dIn_sub hκD (dIn_map K) α i
    refine ⟨c, RingHom.mem_ker.2 (ker_of_alg G hΘ c ?_), e⟩
    rw [← e, map_mul, map_natCast, ← coeff_map, hκ1Θ, map_zero, mul_zero]
  have hc1 : constantCoeff κ₁ = 0 := by
    rw [hκ1, map_sub, hκ0, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hK, if_pos rfl,
      map_zero, sub_zero]
  have hJ : ∀ α, ∃ k : ℕ, ∃ c ∈ RingHom.ker θ, (p : Q) ^ k * coeff α κ₁ = algebraMap B Q c :=
    fun α => kerQ F G hΘ _ (by rw [← coeff_map, hκ1Θ, map_zero])
  have hupK2 : cob2 (up Q μ) (map (algebraMap B Q) K) = map (algebraMap B Q) (cob2 μ K) :=
    (map_formalGroupLawCoboundaryTwo _ μ hμ.const K).symm
  have hcob : In (RingHom.ker θ) (cob2 (up Q μ) κ₁) := by
    apply in_ker G hΘ
    · rw [hκ1, formalGroupLawCoboundaryTwo_sub _ hμQ, hupK2]
      exact in_sub (in_mono le_top hcob2) (in_map _)
    · rw [map_formalGroupLawCoboundaryTwo Θ _ hμQ, hΘμ, hκ1Θ, formalGroupLawCoboundaryTwo_zero _ hμC]
  have hsw : In (RingHom.ker θ) (swap κ₁ - κ₁) := by
    apply in_ker G hΘ
    · have : swap κ₁ - κ₁ = map (algebraMap B Q) (K - swap K) := by
        rw [hκ1, swap_sub, hsym, map_sub, ← map_swap]; ring
      rw [this]; exact in_map _
    · rw [map_sub, map_swap, hκ1Θ, swap_zero, sub_zero]
  obtain ⟨e, he0, hel, heJ, heN⟩ := GlobalTheory.T.swap_sub_in_of_cob2_in p B O Q θ F d μ hμ (RingHom.ker θ) (RingHom.ker θ)
    le_rfl κ₁ (Or.inr hD1) hc1 hJ hcob hsw
  have heΘ : map Θ e = 0 := by
    ext α
    obtain ⟨k, c, hc, e'⟩ := heJ α
    rw [coeff_map, zero_of G hΘ _ k c e' (RingHom.mem_ker.1 hc), map_zero]
  have hl : ∀ i, lin (f₀ - e) i = algebraMap B Q (w i) := fun i => by
    have h2 : lin e i = 0 := congrFun hel i
    have h1 := hf0l i
    simp only [lin] at h1 h2 ⊢
    rw [map_sub, h1, h2, sub_zero]
  have hsub : cob1 (up Q μ) (f₀ - e) = map (algebraMap B Q) K + (κ₁ - cob1 (up Q μ) e) := by
    have := formalCoboundary_add hμQ (f₀ - e) e
    rw [sub_add_cancel] at this
    rw [hκ1]
    linear_combination (-1 : MvPowerSeries (Fin d ⊕ Fin d) Q) * this
  refine ⟨f₀ - e, ⟨?_, fun i => ⟨w i, trivial, hl i⟩, ?_⟩, ?_, hl⟩
  · rw [map_sub, hf0c, he0, sub_zero]
  · rw [hsub]; exact in_add (in_map K) (in_mono le_top heN)
  · rw [map_sub, hf0Θ, heΘ, sub_zero]
end GlobalTheory.QLog.KLift
