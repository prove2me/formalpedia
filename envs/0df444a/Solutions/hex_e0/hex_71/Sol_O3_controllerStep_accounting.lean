-- Prove2me | solution 1 for O3.controllerStep_accounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:43.233339+00:00
-- url     : https://prove2.me/submissions/16df2462-6637-4a15-9f5e-33ca29e47352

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
    {cfg : ControllerConfig} {state : ControllerState d}
    (hstate : state.Accounting cfg) (report : TrialReport d) :
    match controllerStep cfg state report with
    | .next state' => state'.Accounting cfg
    | .done finish => finish.Accounting cfg := by
  rcases state with ⟨s, j, total, rejected, history⟩
  simp only [ControllerState.Accounting] at hstate
  subst total
  cases hout : report.outcome <;>
    simp [controllerStep, hout, ControllerState.Accounting,
      ControllerFinish.Accounting, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
end O3
