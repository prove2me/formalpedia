-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.kernel_radial_barrier_of_unit_boundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:55:34.255013+00:00
-- url     : https://prove2.me/submissions/34de503b-e438-43d6-a98a-e2215e7b09da

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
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
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (kernel : SmoothingKernelData p d) (hp : 1 ≤ p)
    (hconv : O3.IsConvexObjective kernel.phi)
    (hphi0 : kernel.phi 0 = 0)
    (hboundary : ∀ u, lpNorm p u = 1 → kernel.phi u > lpNorm p u) :
    ∀ u : Point d, 1 ≤ lpNorm p u → lpNorm p u < kernel.phi u := by
  intro u hu
  let r := lpNorm p u
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hu
  let w : Point d := (1 / r) • u
  have hw : lpNorm p w = 1 := by
    change O3.lpNorm p ((1 / r) • u) = 1
    rw [O3.Stage2RouteC.lpNorm_smul hp, abs_of_pos (one_div_pos.mpr hr)]
    change (1 / r) * r = 1
    field_simp [hr.ne']
  have hstrict := hboundary w hw
  rw [hw] at hstrict
  have ha : 0 ≤ (1 / r : ℝ) := (one_div_pos.mpr hr).le
  have hb : 0 ≤ (1 - 1 / r : ℝ) := by
    rw [sub_nonneg, div_le_one hr]
    exact hu
  have hab : (1 / r : ℝ) + (1 - 1 / r) = 1 := by ring
  have hc := hconv.2 (Set.mem_univ u) (Set.mem_univ (0 : Point d)) ha hb hab
  have hpoint : (1 / r : ℝ) • u + (1 - 1 / r : ℝ) • (0 : Point d) = w := by
    simp [w]
  rw [hpoint, hphi0] at hc
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  have honeDiv : 1 < kernel.phi u / r := by
    rw [div_eq_mul_inv, mul_comm]
    exact lt_of_lt_of_le hstrict (by simpa [one_div] using hc)
  change r < kernel.phi u
  simpa using (lt_div_iff₀ hr).mp honeDiv
end V7.Stage5AboveTwoLowerS5A2Envelope
