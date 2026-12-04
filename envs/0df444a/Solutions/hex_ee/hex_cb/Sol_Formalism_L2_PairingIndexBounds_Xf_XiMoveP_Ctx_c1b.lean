-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.c1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:17:06.972065+00:00
-- url     : https://prove2.me/submissions/0e784a2c-f449-4dfc-947c-4f58baeb0b25

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_02.hex_7e.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9
import Theorems.hex_d5.hex_c0.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_add_le__5b9eb0b7d81f
import Theorems.hex_39.hex_f7.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_approxKc
import Theorems.hex_e9.hex_ea.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ip
import Theorems.hex_f6.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ip_bd
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
import Theorems.hex_36.hex_34.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mul
import Theorems.hex_18.hex_cd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_cj
import Theorems.hex_01.hex_5e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sub
import Theorems.hex_c4.hex_94.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sum
import Theorems.hex_2d.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_nat
import Theorems.hex_8f.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_sub
import Theorems.hex_65.hex_02.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_change
import Theorems.hex_69.hex_84.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_coord
import Theorems.hex_fe.hex_09.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_appr_close
import Theorems.hex_c2.hex_98.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_phi_one
import Theorems.hex_ef.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_exY
import Theorems.hex_bf.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_bd_c
import Theorems.hex_65.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_of_mem
import Theorems.hex_7f.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_sub
import Theorems.hex_78.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_trans
import Theorems.hex_b1.hex_ce.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
import Theorems.hex_3a.hex_35.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lyc__dc5564628594
import Theorems.hex_98.hex_db.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_vac_mem
import Theorems.hex_83.hex_18.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_ly_PT
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
namespace Ctx
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {y : Fin r → Fin (p ^ n)}
    (hy : ∀ a : Fin r → Fin (p ^ n), Φ (fun i => ((a i : ℕ) : ℤ_[p])) = 1 →
      cv D cc δ b₁ (vac D a) ∈ imIntSub (tor0 D cc δ) (cv D cc δ b₁ (lyc D p n ε y))) :
    cv D cc δ b₁ (lyc D p n ε y) ∈ La := by
  apply X.h.sd
  intro v hv
  obtain ⟨ζ, hvζ, hζ⟩ := X.h.coord lam hv
  choose x' hx' using fun j => approxKc D lam X.id (ζ j) (hζ j)
  obtain ⟨Y, hY⟩ := X.exY
  set a' : Fin r → ℤ_[p] := fun i => ∑ j, Y i j * ((x' j : ℕ) : ℤ_[p]) with ha'
  set a : Fin r → Fin (p ^ n) := fun i => ⟨(a' i).appr n, PadicInt.appr_lt _ _⟩ with ha
  have hΦ : Φ (fun i => ((a i : ℕ) : ℤ_[p])) = 1 := by
    have h1 : Φ a' = 1 := X.phi_one (fun j => ((x' j : ℕ) : ℤ_[p])) (by
      intro i
      simp only [ha', map_sum, map_mul, hY])
    rw [← h1]
    apply X.fm
    intro i
    rw [norm_sub_rev]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (PadicInt.appr_spec n (a' i))
  have e : v = cv D cc δ b₁ ((fun i => ∑ j, c i j * ζ j) - vac D a) + cv D cc δ b₁ (vac D a) := by
    rw [cv_sub, ← cv_change X.hc, ← hvζ, sub_add_cancel]
  have hPT : PT p La₁ (cv D cc δ b₁ ((fun i => ∑ j, c i j * ζ j) - vac D a)) := by
    rw [cv_sub, ← cv_change X.hc, ← hvζ]
    exact (PT.trans X.com1 (PT.of_mem hv)).sub (PT.of_mem (vac_mem X.h₁ a))
  show v ∈ imIntSub (tor0 D cc δ) (cv D cc δ b₁ (lyc D p n ε y))
  rw [e]
  refine add_mem ?_ (hy a hΦ)
  have hbν : ∀ i, Bd D lam (((fun i => ∑ j, c i j * ζ j) - vac D a) i) n (-(n : ℤ)) := by
    intro i
    constructor
    · have h1 : Bd D lam (vac D a i) n 0 := (Bd.nat _).mono (by omega) le_rfl
      have h2 : Bd D lam (∑ j, c i j * ζ j) (n + 0) (0 + 0) :=
        Bd.sum _ fun j _ => (X.bd_c i j).mul (hζ j).bd
      exact ((h2.mono (by omega) (by omega)).sub h1).1
    · have : tKc D lam (((fun i => ∑ j, c i j * ζ j) - vac D a) i) =
          (∑ j, tKc D lam (c i j) * (tKc D lam (ζ j) - ((x' j : ℕ) : ℂ_[p]))) +
            (zcH (a' i) - (((a' i).appr n : ℕ) : ℂ_[p])) := by
        simp only [Pi.sub_apply, vac, map_sub, map_sum, map_mul, map_natCast, ha, ha', mul_sub,
          Finset.sum_sub_distrib, hY]
        ring
      rw [this]
      refine norm_add_le' (norm_sum_le' _ _ (pz_pos _).le fun j _ => ?_) (appr_close _ _)
      rw [norm_mul]
      calc _ ≤ 1 * (p : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul (X.cb i j) (hx' j) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  exact X.h₁.pairInt' lam
    (fun i j => (((lyc₂ X.id y i).mul (hbν j).cj).mono (by omega) (by omega)).ip) (ly_PT X.h₁ ε y) hPT
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
