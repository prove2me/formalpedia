-- Prove2me | solution 1 for Formalism.L2.Ker.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:21:11.836761+00:00
-- url     : https://prove2.me/submissions/47c02baa-7509-4734-9268-04eca2298fee

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_87.hex_c4.Thm_Formalism_L2_Ker_primary_pow
import Theorems.hex_58.hex_c6.Thm_Formalism_L2_Ker_expS_cases
import Theorems.hex_e4.hex_a9.Thm_Formalism_L2_Ker_expS_eq_one
import Theorems.hex_88.hex_7a.Thm_Formalism_L2_Ker_loc_of_dvd
import Theorems.hex_db.hex_49.Thm_Formalism_L2_Ker_loc_of_dvd_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (SS : Finset (HeightOneSpectrum (𝓞 E))) (M : Submodule (𝓞 E) W) (c n : ℕ) (hc : 0 < c) (hn0 : 0 < n) {x : W}
    (hn : (n : E) • x ∈ M) (hx : ∀ P ∈ SS, (c : E) • x ∈ localization₂ P.asIdeal M) :
    ∃ s : W, (s ∈ twist₂ M c fun Q => -expS SS Q) ∧ ∀ P ∈ SS, ((c : E)⁻¹ • (s - x)) ∈ localization₂ P.asIdeal M := by
  classical
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc.ne'
  have hcc : ((c : 𝓞 E) * (c : 𝓞 E)) ≠ 0 := by exact_mod_cast (Nat.mul_pos hc hc).ne'
  have hcn : ((c : 𝓞 E) * (n : 𝓞 E)) ≠ 0 := by exact_mod_cast (Nat.mul_pos hc hn0).ne'
  choose k1 hk1 using fun Q : HeightOneSpectrum (𝓞 E) => primary_pow Q _ hcc
  choose k2 hk2 using fun Q : HeightOneSpectrum (𝓞 E) => primary_pow Q _ hcn
  have hfin : {v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ Ideal.span {(c : 𝓞 E) * (n : 𝓞 E)}}.Finite :=
    Ideal.finite_factors (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hcn)
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := SS ∪ hfin.toFinset) (fun Q => Q.asIdeal)
    (fun Q => if Q ∈ SS then k1 Q else k2 Q)
    (fun Q _ => Q.prime) (fun Q _ Q' _ h h' => h (HeightOneSpectrum.ext h')) (fun Q => if Q.1 ∈ SS then 1 else 0)
  have hin : ∀ Q ∈ SS, ∃ t, t ∉ Q.asIdeal ∧ ((c : 𝓞 E) * (c : 𝓞 E)) ∣ t * (1 - ε) := by
    intro Q hQ
    have h1 := hε Q (Finset.mem_union_left _ hQ)
    simp only [hQ, if_true] at h1
    have h2 : 1 - ε ∈ Q.asIdeal ^ k1 Q := by
      have : 1 - ε = -(ε - 1) := by ring
      rw [this]; exact neg_mem h1
    exact hk1 Q _ h2
  have hout : ∀ Q, Q ∉ SS → (c : E)⁻¹ • (ε • x) ∈ localization₂ Q.asIdeal M := by
    intro Q hQ
    by_cases hd : ((c : 𝓞 E) * (n : 𝓞 E)) ∈ Q.asIdeal
    · have hQT : Q ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        show Q.asIdeal ∣ _
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hd
      have h1 := hε Q (Finset.mem_union_right _ hQT)
      simp only [hQ, if_false, sub_zero] at h1
      obtain ⟨t, ht, r, hr⟩ := hk2 Q _ h1
      exact loc_of_dvd M Q hcE hn ht hr
    · exact loc_of_dvd M Q hcE hn hd rfl
  refine ⟨ε • x, ?_, fun P hP => ?_⟩
  · rw [mem_twO]
    intro Q
    by_cases hQ : Q ∈ SS
    · have h1 : expS SS Q = 1 := by unfold expS; rw [if_pos hQ]
      rw [h1, zpow_neg_one, inv_inv, smul_comm]
      exact Submodule.smul_mem _ ε (hx Q hQ)
    · rcases expS_cases SS Q with h | h | h
      · exact absurd (expS_eq_one SS Q h) hQ
      · rw [h, neg_zero, zpow_zero, inv_one, one_smul]
        have h2 := nat_smul_mem _ c (hout Q hQ)
        rwa [smul_smul, mul_inv_cancel₀ hcE, one_smul] at h2
      · rw [h, neg_neg, zpow_one]; exact hout Q hQ
  · obtain ⟨t, ht, r, hr⟩ := hin P hP
    exact loc_of_dvd_sq M P hcE (hx P hP) ht hr
end Formalism.L2.Ker
