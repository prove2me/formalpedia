-- Prove2me | solution 1 for OddPerfectNumber.k_one_q2_five_q3_thirteen_q4_79_no_five_source_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-09-15T01:39:04.243526+00:00
-- url     : https://prove2.me/submissions/d9577887-25aa-4c79-80fe-b3e3f779fae5

import Mathlib
import Theorems.hex_5d.hex_b5.Thm_OddPerfectNumber_k_one_p5_no_local_sigma_source_general_v2

theorem solution (sigma a b c e : Nat)
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2 * b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2 * c + 1), 13 ^ i) *
      (∑ i ∈ Finset.range (2 * e + 1), 79 ^ i))
    (hdiv : 5 ∣ sigma) :
    False := by
  have horder3 : orderOf (3 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (x := (3 : ZMod 5)) (by norm_num)).2
    constructor
    · decide
    · intro n hn hnpos
      interval_cases n <;> decide
  have horder13 : orderOf (13 : ZMod 5) = 4 := by
    have hcast : (13 : ZMod 5) = (3 : ZMod 5) := by decide
    rw [hcast, horder3]
  have horder79 : orderOf (79 : ZMod 5) = 2 := by
    apply (orderOf_eq_iff (x := (79 : ZMod 5)) (by norm_num)).2
    constructor
    · decide
    · intro n hn hnpos
      interval_cases n <;> decide
  have even_not_dvd_odd : ∀ (n t : Nat), Even n → ¬ n ∣ 2 * t + 1 := by
    intro n t hn hnd
    rcases hn with ⟨k, hk⟩
    rcases hnd with ⟨u, hu⟩
    have hu' : 2 * t + 1 = (k + k) * u := by simpa [hk] using hu
    have hu'' : 2 * t + 1 = 2 * (k * u) := by
      calc
        2 * t + 1 = (k + k) * u := hu'
        _ = 2 * (k * u) := by ring
    omega
  have h3 : ¬ orderOf (3 : ZMod 5) ∣ 2 * a + 1 := by
    rw [horder3]
    exact even_not_dvd_odd _ _ ⟨2, by omega⟩
  have h13 : ¬ orderOf (13 : ZMod 5) ∣ 2 * c + 1 := by
    rw [horder13]
    exact even_not_dvd_odd _ _ ⟨2, by omega⟩
  have h79 : ¬ orderOf (79 : ZMod 5) ∣ 2 * e + 1 := by
    rw [horder79]
    exact even_not_dvd_odd _ _ ⟨1, by omega⟩
  exact OddPerfectNumber.k_one_p5_no_local_sigma_source_general_v2
    sigma a b c e 13 79 hsigma hdiv h3 h13 h79
