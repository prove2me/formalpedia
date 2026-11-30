-- Prove2me | solution 1 for Nikodym.Params.D_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:26:22.662023+00:00
-- url     : https://prove2.me/submissions/be165f8d-a28c-46a6-aab7-975406b47082

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_62.hex_56.Thm_Nikodym_Params_sum_two_pow_pred
import Theorems.hex_53.hex_21.Thm_Nikodym_Params_Q_pow_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i ^ (n * 2 ^ (i - 1)) ≤ q ^ (2 ^ (i - 1) - 1) := by
  have hsplit : D n q i ^ (n * 2 ^ (i - 1)) =
      ∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - 1 - j)) := by
    rw [D, ← prod_pow]
    refine prod_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i - 1 := Nat.le_sub_one_of_lt (mem_Ico.1 hj).2
    have : n * 2 ^ (i - 1) = n * 2 ^ j * 2 ^ (i - 1 - j) := by
      calc
        n * 2 ^ (i - 1) = n * 2 ^ (j + (i - 1 - j)) := by rw [Nat.add_sub_of_le hji]
        _ = n * (2 ^ j * 2 ^ (i - 1 - j)) := by rw [pow_add]
        _ = n * 2 ^ j * 2 ^ (i - 1 - j) := by ring
    rw [this, pow_mul]
  have hprod :
      (∏ j ∈ Ico 1 i, (Q n q j ^ (n * 2 ^ j)) ^ (2 ^ (i - 1 - j))) ≤
        ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - 1 - j)) :=
    prod_le_prod' fun j _ ↦ pow_le_pow_left' (Q_pow_le hn hq j) _
  calc
    D n q i ^ (n * 2 ^ (i - 1)) = _ := hsplit
    _ ≤ ∏ j ∈ Ico 1 i, q ^ (2 ^ (i - 1 - j)) := hprod
    _ = q ^ (2 ^ (i - 1) - 1) := by rw [prod_pow_eq_pow_sum, sum_two_pow_pred hi]
end Nikodym.Params
