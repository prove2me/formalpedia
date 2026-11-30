-- Prove2me | solution 1 for GlobalTheory.SUSplit.unit_scalar_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:17.690147+00:00
-- url     : https://prove2.me/submissions/b2ce28bf-592f-411d-aa73-3b6165a7ccd6

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Theorems.hex_5d.hex_ba.Thm_GlobalTheory_SUSplit_norm_eq_one_of_pow
import Theorems.hex_e3.hex_cc.Thm_GlobalTheory_SUSplit_norm_det_of_mem
import Theorems.hex_2a.hex_2a.Thm_GlobalTheory_SUSplit_smul_mem_UJset_iff
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_SUSplit_smul_mem_Kset_iff
import Theorems.hex_d4.hex_6b.Thm_GlobalTheory_SUSplit_inv_smul_mem_SUset
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}
namespace GlobalTheory.SUSplit
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool), (∀ g ∈ UJset ε, ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ g₀ ∈ SUset ε, g = z • g₀ ∧ (g ∈ Kset ε ↔ g₀ ∈ KS ε)) ∧ (∀ z : ℂ, ‖z‖ = 1 → ∀ g₀ ∈ SUset ε, z • g₀ ∈ UJset ε ∧ (g₀ ∈ KS ε → z • g₀ ∈ Kset ε)) ∧ ∀ g ∈ UJset ε, ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (ζ : Matrix (Fin n) (Fin n) ℂ → ℂ), IsOpen U ∧ g ∈ U ∧ ContinuousOn ζ U ∧ ∀ x ∈ U, x ∈ UJset ε → ‖ζ x‖ = 1 ∧ (ζ x)⁻¹ • x ∈ SUset ε := by
  intro n hn ε
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq g.det (by omega : 0 < n)
    have hzn : ‖z‖ = 1 := norm_eq_one_of_pow hn0 (by rw [hz]; exact norm_det_of_mem hg)
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact zero_ne_one hzn
    have hmem := inv_smul_mem_SUset hg hzn hz
    refine ⟨z, hzn, z⁻¹ • g, hmem, ?_, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
    · have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
      show g ∈ Kset ε ↔ (z⁻¹ • g ∈ Kset ε ∧ (z⁻¹ • g).det = 1)
      rw [smul_mem_Kset_iff hzi]
      exact ⟨fun h => ⟨h, hmem.2⟩, fun h => h.1⟩
  · intro z hz g₀ hg₀
    exact ⟨(smul_mem_UJset_iff hz).2 hg₀.1, fun h => (smul_mem_Kset_iff hz).2 h.1⟩
  · intro g hg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq g.det (by omega : 0 < n)
    have hdg : g.det ≠ 0 := by
      intro h; have := norm_det_of_mem hg; rw [h, norm_zero] at this; exact zero_ne_one this
    have hcont : Continuous fun x : Matrix (Fin n) (Fin n) ℂ => x.det / g.det :=
      (continuous_id.matrix_det).div_const _
    refine ⟨{x | 0 < (x.det / g.det).re},
      fun x => z * Complex.exp (Complex.log (x.det / g.det) / n), ?_, ?_, ?_, ?_⟩
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp hcont)
    · show 0 < (g.det / g.det).re
      rw [div_self hdg]; simp
    · refine continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn ?_)
      exact (ContinuousOn.clog hcont.continuousOn
        (fun x hx => Complex.mem_slitPlane_iff.2 (Or.inl hx))).div_const _
    · intro x hxU hx
      have hw0 : x.det / g.det ≠ 0 := by
        intro h; have hxU' : 0 < (x.det / g.det).re := hxU; rw [h] at hxU'; simp at hxU'
      have hpow : (z * Complex.exp (Complex.log (x.det / g.det) / n)) ^ n = x.det := by
        rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn0 : (n : ℂ) ≠ 0),
          Complex.exp_log hw0, hz, mul_div_cancel₀ _ hdg]
      have hnorm : ‖z * Complex.exp (Complex.log (x.det / g.det) / n)‖ = 1 :=
        norm_eq_one_of_pow hn0 (by rw [hpow]; exact norm_det_of_mem hx)
      exact ⟨hnorm, inv_smul_mem_SUset hx hnorm hpow⟩
end GlobalTheory.SUSplit
