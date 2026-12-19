-- Prove2me | solution 1 for PrimeGap186.trial_packed_digit
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:54:07.703549+00:00
-- url     : https://prove2.me/submissions/1c491cee-c8c5-4e7c-ab98-97f77101597b

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
theorem solution {ι : Type} (s : Finset ι) (B r : ℕ) (c d : ι → ℕ)
    (h : ∑ i ∈ s, c i < B) :
    (∑ i ∈ s, c i * B^(d i)) / B^r % B = ∑ i ∈ s, if d i = r then c i else 0 := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h
  let l := fun i => if d i < r then c i * B^(d i) else 0
  let m := fun i => if d i = r then c i else 0
  let u := fun i => if r < d i then c i * B^(d i-(r+1)) else 0
  have splitAt (i : ι) : c i * B^(d i) = l i + B^r * (m i + B * u i) := by
    unfold l m u
    rcases lt_trichotomy (d i) r with hl|he|hu
    · simp [hl,hl.ne,not_lt.mpr hl.le]
    · simp [he,mul_comm]
    · simp only [if_neg (not_lt.mpr hu.le),if_neg hu.ne',if_pos hu,zero_add]
      calc
        _ = c i * (B^(r+1) * B^(d i-(r+1))) := by
          rw [←pow_add,Nat.add_sub_of_le hu]
        _ = _ := by rw [pow_succ]; ring
  have low : (∑ i ∈ s, l i) < B^r := by
    cases r with
    | zero => simp [l]
    | succ k =>
      rw [pow_succ']
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right h (pow_pos hb k))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      unfold l
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
      · exact Nat.zero_le _
  have mid : (∑ i ∈ s, m i) < B := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) h
    intro i _
    unfold m
    split <;> omega
  have he : (∑ i ∈ s, c i * B^(d i)) =
      (∑ i ∈ s, l i) + B^r * ((∑ i ∈ s, m i) + B * ∑ i ∈ s, u i) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => splitAt i)
  rw [he,Nat.add_mul_div_left _ _ (pow_pos hb r),Nat.div_eq_of_lt low,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mid]
