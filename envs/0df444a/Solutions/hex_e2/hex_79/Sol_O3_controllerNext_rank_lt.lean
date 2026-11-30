-- Prove2me | solution 1 for O3.controllerNext_rank_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:08.822557+00:00
-- url     : https://prove2.me/submissions/20cdd99b-53de-4964-92e6-942a873c9653

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    {state state' : ControllerState d}
    (hs : state.scaleEpoch ≤ caps.scaleCap)
    (hj : state.radiusLevel ≤ caps.radiusCap)
    (hvalid : TrialValid oracle gradientSize cfg.eps L R
      (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state))
    (hnext : ControllerNext routine cfg state' state) :
    controllerRank caps state' < controllerRank caps state := by
  unfold ControllerNext at hnext
  unfold currentTrial at hvalid hnext
  generalize hr : routine (state.scale cfg) (state.radius cfg) = report at hvalid hnext
  rcases state with ⟨s, j, total, rejected, history⟩
  simp only [ControllerState.scale, ControllerState.radius] at hvalid
  cases hout : report.outcome with
  | success x => simp [controllerStep, hout] at hnext
  | scale kind =>
      have hML : cfg.scaleAt s < L := by
        simpa [TrialValid, hout] using hvalid.2.2
      have hslt : s < caps.scaleCap := by
        by_contra hnot
        have hcaps : caps.scaleCap ≤ s := Nat.le_of_not_gt hnot
        exact (not_lt_of_ge (caps.scaleDominates s hcaps)) hML
      simp [controllerStep, hout] at hnext
      subst state'
      have hsub : caps.scaleCap - s = caps.scaleCap - (s + 1) + 1 := by omega
      simp only [controllerRank]
      rw [hsub, Nat.add_mul]
      omega
  | radius x =>
      have hDR : cfg.radiusAt s j < R := by
        have hsem := hvalid.2.2
        rw [hout] at hsem
        exact hsem.2
      have hjlt : j < caps.radiusCap := by
        by_contra hnot
        have hcaps : caps.radiusCap ≤ j := Nat.le_of_not_gt hnot
        exact (not_lt_of_ge (caps.radiusDominates s j hs hcaps)) hDR
      simp [controllerStep, hout] at hnext
      subst state'
      have hsub : caps.radiusCap - j = caps.radiusCap - (j + 1) + 1 := by omega
      simp only [controllerRank]
      rw [hsub]
      omega
end O3
