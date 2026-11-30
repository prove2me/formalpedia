-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardSlope_of_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:50.815957+00:00
-- url     : https://prove2.me/submissions/d5d07d8e-c643-4afc-a86e-9d3e3152a4d0

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H z : ℝ} (hH : 0 ≤ H) (hz3 : 3 * H < z) :
    hardSlope eps H z = 2 * eps := by
  have hzH : ¬ z ≤ H := by intro h; linarith
  simp [hardSlope, hzH, not_le.mpr hz3]
end V7.Stage6StrictDeterministic
