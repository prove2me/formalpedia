-- Prove2me | solution 1 for Formalism.L2.G.Pend.subst_coordZA_zOfX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:37:49.132583+00:00
-- url     : https://prove2.me/submissions/82e41b68-c9b7-4a70-a4f3-0c9950be2bce

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Theorems.hex_c3.hex_f7.Thm_Formalism_L2_G_Pend_subst_lin
import Theorems.hex_24.hex_1a.Thm_Formalism_L2_G_Pend_dualK
import Theorems.hex_88.hex_2b.Thm_Formalism_L2_G_Pend_hasSubst_coordZA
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
variable {X : Sys p} (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ} {La : X.Lt j}
  {La' : X.Lt (j + 1)} (φ : Frm X j La La')
namespace Formalism.L2.G.Pend
theorem _root_.solution (z : X.ZA j) :
    MvPowerSeries.subst (X.coordZA Kc j) (zOfX X Kc j z) = MvPowerSeries.X z := by
  obtain ⟨v, s, a, b⟩ := z
  have he : Even (X.G.P.n' v) := (X.G.P.setting v).even
  simp only [zOfX]
  split_ifs with h
  · rw [subst_lin (hasSubst_coordZA Kc)]
    simp only [MvPowerSeries.subst_X (hasSubst_coordZA Kc), Sys.coordZA, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem s (by simp [h])]
    · simp only [← mul_assoc, ← map_mul MvPowerSeries.C, ← Finset.sum_mul, ← map_sum MvPowerSeries.C]
      rw [dualK (X.om v) Kc he s s rfl]
      simp
    · intro s' hs' hne
      have hs'' : IsOddPos s' := (Finset.mem_filter.1 hs').2
      simp only [← mul_assoc, ← map_mul MvPowerSeries.C, ← Finset.sum_mul, ← map_sum MvPowerSeries.C]
      rw [dualK (X.om v) Kc he s s' (by rw [show s.val % 2 = 1 from h, show s'.val % 2 = 1 from hs''])]
      simp [Ne.symm hne]
  · rw [subst_lin (hasSubst_coordZA Kc)]
    simp only [MvPowerSeries.subst_X (hasSubst_coordZA Kc), Sys.coordZA, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem s (by simp [h])]
    · simp only [← mul_assoc, ← map_mul MvPowerSeries.C, ← Finset.sum_mul, ← map_sum MvPowerSeries.C]
      simp only [mul_comm (algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] ((X.om v).om _))))]
      rw [dualK (X.om v) Kc he s s rfl]
      simp
    · intro s' hs' hne
      have hs'' : ¬ IsOddPos s' := (Finset.mem_filter.1 hs').2
      have h1 : s.val % 2 = 0 := by have : ¬ s.val % 2 = 1 := h; omega
      have h2 : s'.val % 2 = 0 := by have : ¬ s'.val % 2 = 1 := hs''; omega
      simp only [← mul_assoc, ← map_mul MvPowerSeries.C, ← Finset.sum_mul, ← map_sum MvPowerSeries.C]
      simp only [mul_comm (algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] ((X.om v).om _))))]
      rw [dualK (X.om v) Kc he s' s (by rw [h1, h2])]
      simp [hne]
end Formalism.L2.G.Pend
