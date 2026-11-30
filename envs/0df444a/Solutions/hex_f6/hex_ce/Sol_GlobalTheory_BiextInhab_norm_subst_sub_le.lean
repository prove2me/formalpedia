-- Prove2me | solution 1 for GlobalTheory.BiextInhab.norm_subst_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:50:20.468404+00:00
-- url     : https://prove2.me/submissions/b016d0b8-7a57-4200-904d-a46ddd16820d

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_76.hex_8d.Thm_GlobalTheory_BiextInhab_coeff_laK_single
import Theorems.hex_98.hex_a7.Thm_GlobalTheory_BiextInhab_coeff_laK_of_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open Formalism.G
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ} {τ : Type}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution {P Q : ZMod d → MvPowerSeries τ ℤ_[l]} (hP : ∀ i, constantCoeff (P i) = 0)
    (hQ : ∀ i, constantCoeff (Q i) = 0) (h : ∀ i, (l : MvPowerSeries τ ℤ_[l]) ∣ P i - Q i) (j : ZMod d) (n : τ →₀ ℕ) :
    ‖coeff n (subst (fun i => map PadicInt.Coe.ringHom (P i)) (laK ℚ_[l] l d j) -
      subst (fun i => map PadicInt.Coe.ringHom (Q i)) (laK ℚ_[l] l d j))‖ ≤ ‖(l : ℚ_[l])‖ := by
  have hPs : HasSubst (fun i => map PadicInt.Coe.ringHom (P i)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp [hP i]
  have hQs : HasSubst (fun i => map PadicInt.Coe.ringHom (Q i)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp [hQ i]
  rw [map_sub, coeff_subst hPs, coeff_subst hQs,
    ← finsum_sub_distrib (coeff_subst_finite hPs _ _) (coeff_subst_finite hQs _ _)]
  refine finsum_induction (fun x : ℚ_[l] => ‖x‖ ≤ ‖(l : ℚ_[l])‖) (by simp)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)) fun m => ?_
  by_cases hm : ∃ e : ℕ, m = Finsupp.single (j - ((2 * e : ℕ) : ZMod d)) (l ^ (2 * e))
  · obtain ⟨e, rfl⟩ := hm
    obtain ⟨c, hc⟩ := dvd_sub_pow_of_dvd_sub (h (j - ((2 * e : ℕ) : ZMod d))) (2 * e)
    rw [coeff_laK_single hl.out, Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      ← smul_sub, ← map_sub, ← map_pow, ← map_pow, ← map_sub, hc, coeff_map, ← Nat.cast_pow l (2 * e + 1),
      ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]
    have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
    have e1 : ((l : ℚ_[l]) ^ e)⁻¹ * ((l : ℚ_[l]) ^ (2 * e + 1) * PadicInt.Coe.ringHom (coeff n c)) =
        (l : ℚ_[l]) * ((l : ℚ_[l]) ^ e * PadicInt.Coe.ringHom (coeff n c)) := by
      field_simp
      ring
    rw [e1, norm_mul, norm_mul, norm_pow]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ?_) (norm_nonneg _) (coeff n c).2)
    exact Padic.norm_p_lt_one.le
  · push Not at hm
    simp [coeff_laK_of_ne j m hm]
end GlobalTheory.BiextInhab
