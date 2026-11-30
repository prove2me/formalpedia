-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.two_lt_three_mul_log_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:37:36.111668+00:00
-- url     : https://prove2.me/submissions/1bcf8060-f64c-4f9f-b9db-d3f410524515

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) < 3 * Real.log d := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd_real
  have hlog : Real.log 2 ≤ Real.log d := Real.strictMonoOn_log.monotoneOn
    (by norm_num) hd_pos hd_real
  have hlog_two : (2 : ℝ) < 3 * Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  nlinarith
end V7.Stage5AboveTwoLower
