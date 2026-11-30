-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_of_geC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:44:43.749136+00:00
-- url     : https://prove2.me/submissions/28f4f8c7-3e53-4288-9843-d7c5426e9551

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_e4.hex_ef.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_intKF
import Theorems.hex_50.hex_5a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_RK_iff
import Theorems.hex_07.hex_18.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_zpow_mem_RK
import Theorems.hex_a4.hex_14.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vpK_inv_not_mem
import Theorems.hex_2c.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_RK_or
import Theorems.hex_76.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_p_eq
import Theorems.hex_52.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_ne_zero
import Theorems.hex_72.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_scale_iff
import Theorems.hex_44.hex_9c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exists_ab
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (c : X.G.Kf) (g : ℝ) (h : Y.geC (algebraMap X.G.Kf Y.Kc c) g) : X.vGeK c g := by
  have hv : X.vsc g ≠ 0 := vsc_ne_zero Y g
  have hvsc : X.vsc g = vpK X ^ ⌈g * (X.eO : ℝ)⌉ := rfl
  suffices hz : c * (X.vsc g)⁻¹ ∈ RK X by
    unfold Sys.vGeK
    rw [mem_scale_iff]
    refine ⟨c * (X.vsc g)⁻¹, (mem_intKF (X := X)).mpr hz, ?_⟩
    rw [smul_eq_mul, mul_comm, mul_assoc, inv_mul_cancel₀ hv, mul_one]
  by_contra hz
  rcases RK_or Y (c * (X.vsc g)⁻¹) with hz' | ⟨o, ho⟩
  · exact hz hz'
  have hz0 : c * (X.vsc g)⁻¹ ≠ 0 := fun h0 => hz (h0 ▸ (RK X).zero_mem)
  have hπ : vpK X ≠ 0 := fun h0 => by
    rw [h0, zero_mul, inv_eq_zero] at ho
    exact hz0 ho
  have hoK : algebraMap X.G.O X.G.Kf o ≠ 0 := fun h0 => by
    rw [h0, mul_zero, inv_eq_zero] at ho
    exact hz0 ho
  obtain ⟨u, hu1, hu2, hu0, hpu⟩ := p_eq (X := X)
  obtain ⟨a, b, hb, hab, hN⟩ := exists_ab X.eO g
  have hw : c ^ b * (p : X.G.Kf) ^ (-a) ∈ RK X := by
    rw [mem_RK_iff Y, map_mul, map_pow, map_zpow₀, map_natCast]
    exact h a b hb hab
  set m : ℤ := ⌈g * (X.eO : ℝ)⌉ with hm
  set Ok := algebraMap X.G.O X.G.Kf o with hOk
  have hc : c = (vpK X * Ok)⁻¹ * vpK X ^ m := by
    have h1 : c * (X.vsc g)⁻¹ = (vpK X * Ok)⁻¹ := by rw [← ho, inv_inv]
    calc c = c * (X.vsc g)⁻¹ * X.vsc g := by rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
      _ = (vpK X * Ok)⁻¹ * vpK X ^ m := by rw [h1, hvsc]
  have hp : (p : X.G.Kf) = vpK X ^ X.eO * u⁻¹ := by
    rw [← hpu, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  have hid : c ^ b * (p : X.G.Kf) ^ (-a) * (Ok ^ b * u ^ (-a)) =
      vpK X ^ ((m - 1) * (b : ℤ) - (X.eO : ℤ) * a) := by
    rw [hc, hp]
    calc ((vpK X * Ok)⁻¹ * vpK X ^ m) ^ b * (vpK X ^ X.eO * u⁻¹) ^ (-a) * (Ok ^ b * u ^ (-a))
        = (vpK X ^ (-(b : ℤ)) * vpK X ^ (m * b) * vpK X ^ ((X.eO : ℤ) * -a)) *
            (Ok ^ (-(b : ℤ)) * Ok ^ (b : ℤ)) * (u ^ a * u ^ (-a)) := by
          simp only [← zpow_natCast, mul_zpow, inv_zpow', ← zpow_mul, neg_neg]
          ring
      _ = vpK X ^ ((m - 1) * (b : ℤ) - (X.eO : ℤ) * a) := by
          rw [← zpow_add₀ hπ, ← zpow_add₀ hπ, ← zpow_add₀ hoK, ← zpow_add₀ hu0, neg_add_cancel,
            add_neg_cancel, zpow_zero, zpow_zero, mul_one, mul_one]
          congr 1
          ring
  have hPN : vpK X ^ ((m - 1) * (b : ℤ) - (X.eO : ℤ) * a) ∈ RK X := by
    rw [← hid]
    exact (RK X).mul_mem hw ((RK X).mul_mem ((RK X).pow_mem ⟨o, rfl⟩ _) (zpow_mem_RK hu1 hu2 _))
  have hk : 0 ≤ -((m - 1) * (b : ℤ) - (X.eO : ℤ) * a) - 1 := by linarith
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
  have hPn : vpK X ^ (n : ℤ) ∈ RK X := by
    rw [zpow_natCast]
    exact (RK X).pow_mem ⟨X.vp, rfl⟩ _
  have hinv : (vpK X)⁻¹ = vpK X ^ ((m - 1) * (b : ℤ) - (X.eO : ℤ) * a) * vpK X ^ (n : ℤ) := by
    rw [← zpow_add₀ hπ, ← hn, ← zpow_neg_one]
    congr 1
    ring
  exact vpK_inv_not_mem hπ (by rw [hinv]; exact (RK X).mul_mem hPN hPn)
end Formalism.MainNotions.FormalGroupSystem.Pf
