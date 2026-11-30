-- Prove2me | solution 1 for ThreeSumApsp.UpperPowPolylog.exists_isPowPolylog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:45:00.554174+00:00
-- url     : https://prove2.me/submissions/606d59c6-afb9-47a1-915d-11c73567f6fa

import Definitions.hex_fe.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowLittleO
import Definitions.hex_d2.hex_fa.Def_Submission_ThreeSumApsp_Util_Asymptotics_UpperBounds
import Theorems.hex_81.hex_0c.Thm_ThreeSumApsp_Dominated_const_mul
import Theorems.hex_91.hex_d5.Thm_ThreeSumApsp_Dominated_trans
import Theorems.hex_1f.hex_b9.Thm_ThreeSumApsp_IsBigOPow_abs
import Theorems.hex_45.hex_3e.Thm_ThreeSumApsp_IsBigOPow_const_mul
import Theorems.hex_23.hex_db.Thm_ThreeSumApsp_IsBigOPow_mono
import Theorems.hex_f9.hex_34.Thm_ThreeSumApsp_IsPowLittleO_const_mul
import Theorems.hex_f0.hex_42.Thm_ThreeSumApsp_IsPowLittleO_mono
import Theorems.hex_24.hex_8f.Thm_ThreeSumApsp_IsPowPolylog_abs
import Theorems.hex_13.hex_a9.Thm_ThreeSumApsp_IsPowPolylog_const_mul
import Theorems.hex_33.hex_84.Thm_ThreeSumApsp_IsPowPolylog_mono
import Theorems.hex_c1.hex_c4.Thm_ThreeSumApsp_isPowPolylog_rpow_mul_log_pow


set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f f' g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.UpperPowPolylog
namespace ThreeSumApsp.UpperPowPolylog
theorem _root_.solution (h : UpperPowPolylog f a) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ IsPowPolylog g a ∧ ∀ᶠ n in atTop, f n ≤ g n := by
  obtain ⟨C, e, hC⟩ := h
  exact ⟨fun n => |C * ((n : ℝ) ^ a * Real.log n ^ e)|, fun n => abs_nonneg _,
    ((isPowPolylog_rpow_mul_log_pow a e).const_mul C).abs,
    hC.mono fun n hn => hn.trans (le_abs_self _)⟩
end ThreeSumApsp.UpperPowPolylog
