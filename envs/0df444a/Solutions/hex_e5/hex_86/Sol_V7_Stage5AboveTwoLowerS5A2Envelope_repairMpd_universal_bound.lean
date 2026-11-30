-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairMpd_universal_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:06:36.009792+00:00
-- url     : https://prove2.me/submissions/970a2611-5a30-4cfe-bfba-e026b0414a74

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    repairMpd p d ≤
      (15 * Real.exp (2 / 3)) * min p (Real.log d) := by
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast
    (lt_of_lt_of_le (by decide : 1 < 2) hd))
  have hexp : 1 ≤ Real.exp (2 / 3 : ℝ) := Real.one_le_exp (by norm_num)
  unfold repairMpd
  split_ifs with hregime
  · by_cases hsmall : p ≤ Real.log d
    · rw [min_eq_left hsmall]
      nlinarith [mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ p)]
    · rw [min_eq_right (le_of_not_ge hsmall)]
      have hpLog : p ≤ 3 * Real.log d := hregime
      nlinarith [mul_le_mul_of_nonneg_right hexp hlog.le]
  · have hle : Real.log d ≤ p := by
      have : 3 * Real.log d < p := lt_of_not_ge hregime
      linarith
    rw [min_eq_right hle]
end V7.Stage5AboveTwoLowerS5A2Envelope
