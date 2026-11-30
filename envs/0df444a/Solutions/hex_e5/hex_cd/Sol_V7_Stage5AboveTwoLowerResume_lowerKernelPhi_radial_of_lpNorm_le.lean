-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.lowerKernelPhi_radial_of_lpNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:43:22.481022+00:00
-- url     : https://prove2.me/submissions/54923f52-caad-4a87-aab7-4e0318228d17

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p r theta : ℝ}
    (hr : r ≠ 0) (htheta : 1 < theta) {d : ℕ}
    (hmono : ∀ u : Point d, lpNorm p u ≤ lpNorm r u) :
    ∀ u : Point d, 1 ≤ lpNorm p u →
      lpNorm p u < lowerKernelPhi r theta u := by
  intro u hu
  rw [lowerKernelPhi_eq_norm_power hr]
  have hbase : lpNorm p u ≤ lpNorm r u := hmono u
  have hexp : 1 < 2 * theta := by linarith
  have hself : lpNorm p u ≤ lpNorm p u ^ (2 * theta) := by
    rcases hu.eq_or_lt with heq | hlt
    · rw [← heq]
      simp
    · exact (Real.self_lt_rpow_of_one_lt hlt hexp).le
  have hpow : lpNorm p u ^ (2 * theta) ≤ lpNorm r u ^ (2 * theta) :=
    Real.rpow_le_rpow (O3.lpNorm_nonneg p u) hbase (by linarith)
  have hnonneg : 0 ≤ lpNorm r u ^ (2 * theta) :=
    Real.rpow_nonneg (O3.lpNorm_nonneg r u) _
  nlinarith
end V7.Stage5AboveTwoLowerResume
