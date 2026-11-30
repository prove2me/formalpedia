-- Prove2me | solution 1 for O3.belowWeight_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:56:05.766782+00:00
-- url     : https://prove2.me/submissions/ae352b69-f895-4ed4-91cd-295fca4e7503

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_aa.hex_9b.Thm_O3_belowWeight_succ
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


attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.belowWeight_one

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M tau : ℝ} (htau : tau ≠ 1) :
    ∀ {N : ℕ}, 1 ≤ N →
      belowWeight M tau N = (1 / M) / (1 - tau) ^ (N - 1) := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
      cases N with
      | zero => simp
      | succ N =>
          have hprev : 1 ≤ N + 1 := by omega
          rw [belowWeight_succ hprev, ih hprev]
          have hden : 1 - tau ≠ 0 := sub_ne_zero.mpr (Ne.symm htau)
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hden]
end O3
