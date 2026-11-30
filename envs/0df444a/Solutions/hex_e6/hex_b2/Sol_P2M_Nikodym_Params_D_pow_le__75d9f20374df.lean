-- Prove2me | solution 1 for P2M_Nikodym_Params_D_pow_le__75d9f20374df
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:59:02.219841+00:00
-- url     : https://prove2.me/submissions/e3dfca53-11b9-45f4-8f7e-e12807c6182b

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_fb.hex_5c.Thm_Nikodym_Params_D_pow_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ^ n ≤ q := by
  have h := D_pow_le hn hq hi
  have hle : q ^ (2 ^ (i - 1) - 1) ≤ q ^ (2 ^ (i - 1)) :=
    Nat.pow_le_pow_right (Nat.succ_le_iff.mp hq) (Nat.sub_le _ _)
  have : (D n q i ^ n) ^ (2 ^ (i - 1)) ≤ q ^ (2 ^ (i - 1)) := by
    rw [← pow_mul]
    exact h.trans hle
  exact (Nat.pow_le_pow_iff_left (pow_ne_zero _ two_ne_zero)).1 this
end Nikodym.Params
