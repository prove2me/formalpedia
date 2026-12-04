-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:04.586797+00:00
-- url     : https://prove2.me/submissions/feb04c73-85ea-4c62-8baa-a43cbee643c2

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_fK_cjK
import Theorems.hex_58.hex_03.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tKc_cjK
import Theorems.hex_5a.hex_14.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_idem_norm
import Theorems.hex_57.hex_80.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_approxK
import Theorems.hex_e9.hex_ea.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ip
import Theorems.hex_f6.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ip_bd
import Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
import Theorems.hex_36.hex_34.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mul
import Theorems.hex_18.hex_cd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_cj
import Theorems.hex_01.hex_5e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sub
import Theorems.hex_2d.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_nat
import Theorems.hex_8f.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_sub
import Theorems.hex_e0.hex_3c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_smul
import Theorems.hex_69.hex_84.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_coord
import Theorems.hex_34.hex_9f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_ipOf
import Theorems.hex_65.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_of_mem
import Theorems.hex_7f.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_sub
import Theorems.hex_b1.hex_ce.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
import Theorems.hex_c6.hex_d5.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_bd_q
import Theorems.hex_98.hex_db.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_vac_mem
import Theorems.hex_b7.hex_c9.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_le_pow_of_inv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_Hf_im_swap
import Theorems.hex_8f.hex_87.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_O
import Theorems.hex_f1.hex_3a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_dvd_of_normC
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (h₁ : LB D cc δ p La₁ b₁) (hId : IsIdem D lam (2 * n + 2) ε) {a : Fin r → Fin (p ^ n)}
    (ha : ∀ i, cv D cc δ b₁ (vac D a) ∈ imIntSub (tor0 D cc δ)
      (fK D ((ε : D.host.K) * ((p : D.host.K) ^ n)⁻¹) • ee D cc δ b₁ i)) (i : Fin r) : (a i : ℕ) = 0 := by
  set q : D.host.K := (ε : D.host.K) * ((p : D.host.K) ^ n)⁻¹ with hq
  set χ : Fin r → D.host.K := fun i => cjK D q * vac D a i with hχ
  have hbχ : ∀ i, Bd D lam (χ i) (-((n : ℤ) + 2)) n := fun i =>
    ((bd_q hId).cj.mul (Bd.nat _)).mono (by omega) (by omega)
  have hxe : cv D cc δ b₁ χ = fK D (cjK D q) • cv D cc δ b₁ (vac D a) := cv_smul _ _ _
  have hp0K : (p : D.host.K) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hPT : PT p La₁ (cv D cc δ b₁ χ) := by
    refine ⟨n, ?_⟩
    obtain ⟨ε', hε'⟩ := conj_O D ε
    have hεK : (ε' : D.host.K) = cjK D (ε : D.host.K) := Subtype.ext hε'
    have : ((p : ℂ) ^ n) • cv D cc δ b₁ χ = fK D (ε' : D.host.K) • cv D cc δ b₁ (vac D a) := by
      rw [hxe, smul_smul, hεK, hq, map_mul, map_mul, map_inv₀, map_inv₀, map_pow, map_pow, map_natCast,
        map_natCast]
      congr 1
      have : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      field_simp
    rw [this]
    exact h₁.ok _ _ (vac_mem h₁ a)
  have hmem : cv D cc δ b₁ χ ∈ La₁ := by
    apply h₁.sd
    intro w hw
    obtain ⟨ω, hwω, hω⟩ := h₁.coord lam hw
    choose m hm using fun j => approxK D lam hId (ω j) (hω j)
    have e : w = cv D cc δ b₁ (ω - vac D m) + cv D cc δ b₁ (vac D m) := by
      rw [cv_sub, ← hwω, sub_add_cancel]
    show w ∈ imIntSub (tor0 D cc δ) (cv D cc δ b₁ χ)
    rw [e]
    refine add_mem ?_ ?_
    · have hb : ∀ j, Bd D lam ((ω - vac D m) j) (-(n : ℤ)) 0 := by
        intro j
        refine ⟨?_, ((hω j).bd.sub (Bd.nat _)).2⟩
        simp only [Pi.sub_apply, vac, map_sub, map_natCast]
        exact hm j
      refine h₁.pairInt' lam
        (fun i j => (((hbχ i).mul (hb j).cj).mono (by omega) (by omega)).ip) hPT ?_
      rw [cv_sub, ← hwω]
      exact (PT.of_mem hw).sub (PT.of_mem (vac_mem h₁ m))
    · refine sum_mem fun j _ => ?_
      have e2 : fK D (vac D m j) • ee D cc δ b₁ j = (m j : ℕ) • ee D cc δ b₁ j := by
        rw [← Nat.cast_smul_eq_nsmul ℂ]; simp [vac]
      rw [e2]
      refine nsmul_mem ?_ _
      obtain ⟨k, hk⟩ := ha j
      refine ⟨-k, ?_⟩
      rw [hxe, Hf_smul_left, fK_cjK, ← Hf_smul_right, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.Hf_im_swap, hk]
      push_cast; rfl
  have h1 := (h₁.ipOf lam hmem i).2
  obtain ⟨-, he, -⟩ := idem_norm D lam (by omega) hId
  have e : tKc D lam (χ i) = tK D lam (ε : D.host.K) * (((p : ℂ_[p]) ^ n)⁻¹ * ((a i : ℕ) : ℂ_[p])) := by
    simp only [hχ, hq, vac, map_mul, tKc_cjK, map_inv₀, map_pow, map_natCast]
    ring
  rw [e, norm_mul, he, one_mul] at h1
  have h2 := norm_le_pow_of_inv h1
  have h3 : (p ^ n : ℤ) ∣ ((a i : ℕ) : ℤ) := dvd_of_normC (p := p) (by push_cast; exact h2)
  have h4 : p ^ n ∣ (a i : ℕ) := by exact_mod_cast h3
  exact Nat.eq_zero_of_dvd_of_lt h4 (a i).isLt
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
