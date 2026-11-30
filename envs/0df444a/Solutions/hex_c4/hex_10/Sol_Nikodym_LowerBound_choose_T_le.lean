-- Prove2me | solution 1 for Nikodym.LowerBound.choose_T_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:08.655249+00:00
-- url     : https://prove2.me/submissions/96d75654-4546-485d-8adf-617d9a7c8f7f

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
section
namespace Nikodym.LowerBound
open Finset
private theorem one_le_r {d r : ℕ} (hd : 2 ≤ d) (hr : 8 * d ^ 2 ≤ r) : 1 ≤ r := by
  have hdpos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  exact (Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos hdpos))).trans hr
private theorem one_le_q_sub_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ q - 1 :=
  Nat.le_sub_of_add_le (show 1 + 1 ≤ q from hq)
private theorem T_add_one {q r : ℕ} (hq : 2 ≤ q) (hr1 : 1 ≤ r) :
    r * (q - 1) - 1 + 1 = r * (q - 1) :=
  Nat.sub_add_cancel (Nat.mul_le_mul hr1 (one_le_q_sub_one hq))
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
namespace Nikodym.LowerBound
theorem _root_.solution {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r)
    (_hrq : r ≤ q) {k : ℕ} (_hk : 1 ≤ k) (_hkd : k ≤ d) :
    (r * (q - 1) - 1 + k).choose k ≤ q ^ k * (r + k - 1).choose k := by
  set T := r * (q - 1) - 1
  have hr1 := one_le_r hd hr
  have hT1 : T + 1 = r * (q - 1) := T_add_one hq hr1
  have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq
  have hfactor : ∀ i ∈ range k, T + 1 + i ≤ q * (r + i) := by
    intro i _
    rw [hT1]
    calc
      r * (q - 1) + i ≤ r * q + i :=
        Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le q 1)) _
      _ ≤ r * q + q * i := Nat.add_le_add_left (Nat.le_mul_of_pos_left i hqpos) _
      _ = q * (r + i) := by ring
  have hprod : ∏ i ∈ range k, (T + 1 + i) ≤ q ^ k * ∏ i ∈ range k, (r + i) := by
    calc
      ∏ i ∈ range k, (T + 1 + i) ≤ ∏ i ∈ range k, q * (r + i) := prod_le_prod' hfactor
      _ = (∏ i ∈ range k, q) * ∏ i ∈ range k, (r + i) := prod_mul_distrib
      _ = q ^ k * ∏ i ∈ range k, (r + i) := by simp [prod_const, card_range]
  have hL : (T + 1).ascFactorial k = k.factorial * (T + k).choose k :=
    Nat.ascFactorial_eq_factorial_mul_choose T k
  have hR : r.ascFactorial k = k.factorial * (r + k - 1).choose k :=
    Nat.ascFactorial_eq_factorial_mul_choose' r k
  have hasc : (T + 1).ascFactorial k ≤ q ^ k * r.ascFactorial k := by
    simpa [Nat.ascFactorial_eq_prod_range] using hprod
  have : k.factorial * (T + k).choose k ≤
      k.factorial * (q ^ k * (r + k - 1).choose k) := by
    rw [← hL]
    calc
      (T + 1).ascFactorial k ≤ q ^ k * r.ascFactorial k := hasc
      _ = q ^ k * (k.factorial * (r + k - 1).choose k) := by rw [hR]
      _ = k.factorial * (q ^ k * (r + k - 1).choose k) := by ring
  exact Nat.le_of_mul_le_mul_left this k.factorial_pos
end Nikodym.LowerBound
