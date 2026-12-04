-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.scal_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:33.239992+00:00
-- url     : https://prove2.me/submissions/78a9c23a-5ccb-498b-a8ec-814d12fce9a4

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_06.hex_2c.Thm_Formalism_IndefR_Fock_IoExist_prod_range_trunc
import Theorems.hex_54.hex_0f.Thm_Formalism_IndefR_Fock_IoExist_zero_of_card
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (p : D.what₂.Tau → ℕ) (a : ℤ) (e : D.what₂.Tau → ℤ) (t₁ : ∀ τ, Fin (p τ) → ℂ)
    (t₂ : ∀ τ, Fin (m - p τ) → ℂ) (t : D.what₂.Tau → Fin n → ℂ) (h1 : ∀ τ i, t₁ τ i ≠ 0)
    (h2 : ∀ τ j, ‖t₂ τ j‖ = 1) (h3 : ∀ τ c, t τ c ≠ 0) (ap am : D.what₂.Tau → ℕ → ℕ)
    (hap : ∀ τ, Antitone (ap τ)) (ham : ∀ τ, Antitone (am τ)) (hap0 : ∀ τ i, p τ ≤ i → ap τ i = 0)
    (ham0 : ∀ τ b, m - p τ ≤ b → am τ b = 0)
    (hcard : ∀ τ, ((Finset.range (p τ)).filter (fun i => ap τ i ≠ 0)).card +
      ((Finset.range (m - p τ)).filter (fun b => am τ b ≠ 0)).card ≤ n) (τ : D.what₂.Tau) :
    (∏ i, t₁ τ i) ^ (a - e τ) * (∏ j, t₂ τ j) ^ (-a - e τ) * (∏ c, t τ c) ^ (-dExp m p e τ) *
        ((∏ α ∈ Finset.range (p τ), (rowP t τ α * colP p t₁ τ α) ^ ap τ α) *
          ∏ r ∈ Finset.range (m - p τ), (rowM t τ r * colM p t₂ τ r) ^ am τ r) =
      (∏ i, t₁ τ i ^ ((ap τ i : ℤ) + a - e τ)) * (∏ j, t₂ τ j ^ (-(am τ j : ℤ) - a - e τ)) *
        ∏ c, t τ c ^ nuDelta n m p e ap am τ c := by
  have hapn := zero_of_card (hap τ) (le_trans (Nat.le_add_right _ _) (hcard τ)) (hap0 τ)
  have hamn := zero_of_card (ham τ) (le_trans (Nat.le_add_left _ _) (hcard τ)) (ham0 τ)
  have s1 : ∏ α ∈ Finset.range (p τ), colP p t₁ τ α ^ ap τ α = ∏ i : Fin (p τ), t₁ τ i ^ ap τ i := by
    rw [← Fin.prod_univ_eq_prod_range (fun α => colP p t₁ τ α ^ ap τ α)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [colP, i.isLt]
  have s2 : ∏ α ∈ Finset.range (p τ), rowP t τ α ^ ap τ α = ∏ c : Fin n, (t τ c)⁻¹ ^ ap τ c := by
    rw [prod_range_trunc (fun α => rowP t τ α ^ ap τ α) (min_le_left (p τ) n)
        (fun α h _ => by rw [(min_le_iff.mp h).elim (hap0 τ α) (hapn α), pow_zero]),
      ← prod_range_trunc (fun α => rowP t τ α ^ ap τ α) (min_le_right (p τ) n)
        (fun α h _ => by rw [(min_le_iff.mp h).elim (hap0 τ α) (hapn α), pow_zero]),
      ← Fin.prod_univ_eq_prod_range (fun α => rowP t τ α ^ ap τ α)]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [rowP, c.isLt]
  have s3 : ∏ r ∈ Finset.range (m - p τ), colM p t₂ τ r ^ am τ r = ∏ j : Fin (m - p τ), (t₂ τ j)⁻¹ ^ am τ j := by
    rw [← Fin.prod_univ_eq_prod_range (fun r => colM p t₂ τ r ^ am τ r)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [colM, j.isLt, Complex.inv_eq_conj (h2 τ j)]
  have s4 : ∏ r ∈ Finset.range (m - p τ), rowM t τ r ^ am τ r = ∏ c : Fin n, t τ c ^ am τ (n - 1 - c) := by
    rw [prod_range_trunc (fun r => rowM t τ r ^ am τ r) (min_le_left (m - p τ) n)
        (fun α h _ => by rw [(min_le_iff.mp h).elim (ham0 τ α) (hamn α), pow_zero]),
      ← prod_range_trunc (fun r => rowM t τ r ^ am τ r) (min_le_right (m - p τ) n)
        (fun α h _ => by rw [(min_le_iff.mp h).elim (ham0 τ α) (hamn α), pow_zero]),
      ← Finset.prod_range_reflect (fun r => rowM t τ r ^ am τ r) n,
      ← Fin.prod_univ_eq_prod_range (fun c => rowM t τ (n - 1 - c) ^ am τ (n - 1 - c))]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hc := c.isLt
    have hidx : (⟨n - 1 - (n - 1 - (c : ℕ)), by omega⟩ : Fin n) = c := Fin.ext (by simp only; omega)
    simp only [rowM, dif_pos (show n - 1 - (c : ℕ) < n by omega), hidx]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [s1, s2, s3, s4]
  have r1 : ∀ i : Fin (p τ), t₁ τ i ^ ((ap τ i : ℤ) + a - e τ) = t₁ τ i ^ (ap τ i) * t₁ τ i ^ (a - e τ) := by
    intro i; rw [add_sub_assoc, zpow_add₀ (h1 τ i), zpow_natCast]
  have r2 : ∀ j : Fin (m - p τ), t₂ τ j ^ (-(am τ j : ℤ) - a - e τ) = (t₂ τ j)⁻¹ ^ (am τ j) * t₂ τ j ^ (-a - e τ) := by
    intro j
    have hj : t₂ τ j ≠ 0 := by intro h; have := h2 τ j; rw [h, norm_zero] at this; exact zero_ne_one this
    rw [show -(am τ j : ℤ) - a - e τ = -(am τ j : ℤ) + (-a - e τ) by ring, zpow_add₀ hj, _root_.zpow_neg, zpow_natCast, inv_pow]
  have r3 : ∀ c : Fin n, t τ c ^ nuDelta n m p e ap am τ c =
      (t τ c)⁻¹ ^ (ap τ c) * t τ c ^ (am τ (n - 1 - c)) * t τ c ^ (-dExp m p e τ) := by
    intro c
    unfold nuDelta
    rw [show -(ap τ c : ℤ) + (am τ (n - 1 - c) : ℤ) - dExp m p e τ =
        -(ap τ c : ℤ) + (am τ (n - 1 - c) : ℤ) + -dExp m p e τ by ring, zpow_add₀ (h3 τ c), zpow_add₀ (h3 τ c),
      _root_.zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  simp only [r1, r2, r3, Finset.prod_mul_distrib, Finset.prod_zpow]
  ring
end Formalism.IndefR.Fock.IoExist
