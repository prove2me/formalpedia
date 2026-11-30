-- Prove2me | solution 1 for P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:17:57.177454+00:00
-- url     : https://prove2.me/submissions/e19e5c8b-fb20-493a-8cb6-6ee67656c55b

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_a7.hex_a6.Thm_Nikodym_Params_D_sq_le_rpow

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 / (n : ℝ)) := by
  refine (D_sq_le_rpow hn hq hi).trans ?_
  refine rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hq) ?_
  have hinv : 0 ≤ ((2 : ℝ)⁻¹) ^ i := by positivity
  have : 1 - ((2 : ℝ)⁻¹) ^ i ≤ 1 := sub_le_self _ hinv
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.mp hn)
  have : 2 * (1 - (2 : ℝ)⁻¹ ^ i) ≤ 2 * 1 := mul_le_mul_of_nonneg_left this zero_le_two
  exact (div_le_div_iff_of_pos_right hn0).2 (by linarith)
end Nikodym.Params
