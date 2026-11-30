-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.affineTrace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:52:39.286546+00:00
-- url     : https://prove2.me/submissions/674f4064-140f-4c9f-b966-91ecc8732115

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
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
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod) (eps : ℝ) (n : ℕ) :
    StrictTranscriptExact (strictAffineOracle eps method.x0)
      (affineTrace method eps n) := by
  intro obs hobs
  induction n with
  | zero => simp at hobs
  | succ n ih =>
      rw [affineTrace_succ] at hobs
      simp only [List.mem_append, List.mem_singleton] at hobs
      rcases hobs with hobs | rfl
      · exact ih hobs
      · rfl
end V7.Stage6StrictDeterministic
