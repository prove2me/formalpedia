-- Prove2me | solution 1 for Erdos273.reciprocal_prefixes_04
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:14:48.582817+00:00
-- url     : https://prove2.me/submissions/fb6e2a61-ae6f-4933-9846-5f87995bc88f

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Erdos273

private theorem takeWhile_sound {xs : List Nat} {x : Nat} {test : Nat → Bool}
    (h : x ∈ xs.takeWhile test) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : test y = true
    · rw [List.takeWhile_cons_of_pos hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp, hy⟩
      · obtain ⟨hm, ht⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, ht⟩
    · simp [hy] at h

private theorem checkedFourthRow {e f g limit : Nat}
    (h : ¬2^e * 3^f * 5^g * 7^limit < certificateBound)
    (hc : ∀ j : Nat, j < limit → fourthCertificate e f g j = true)
    (j : Nat) : fourthCertificate e f g j = true := by
  by_cases hj : j < limit
  · exact hc j hj
  · have hmon := Nat.mul_le_mul_left (2^e * 3^f * 5^g)
      (Nat.pow_le_pow_right (by decide : 0 < 7) (Nat.le_of_not_gt hj))
    simp [fourthCertificate, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem joinFourth {e f g : Nat} (hc : ∀ h : Nat, fourthCertificate e f g h = true) :
    tripleCertificate e f g = true := by
  change (if 2^e * 3^f * 5^g < certificateBound then
    checkedScan (trialBases.drop 3) (2^e * 3^f * 5^g) (scaleTriple e f g) (divisorsTriple e f g)
    else true) = true
  split
  · change (if stopAt 7 (2^e * 3^f * 5^g) (scaleTriple e f g) (divisorsTriple e f g)
      then true else ((List.range 22).takeWhile
        (fun h => 2^e * 3^f * 5^g * 7^h < certificateBound)).all
        (fun h => checkedScan (trialBases.drop 4) (2^e * 3^f * 5^g * 7^h)
          (scaleTriple e f g * sigmaFor 7 h) (buildDivisors (divisorsTriple e f g) 7 h))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro j hj
      have ht : 2^e * 3^f * 5^g * 7^j < certificateBound :=
        of_decide_eq_true (takeWhile_sound hj).2
      simpa [fourthCertificate, ht] using hc j
  · rfl

private theorem checked_fourth_3_2_1_2 : fourthCertificate 3 2 1 2 = true := by decide +kernel

private theorem checked_fourth_3_2_1_3 : fourthCertificate 3 2 1 3 = true := by decide +kernel

private theorem checked_fourth_3_2_1_4 : fourthCertificate 3 2 1 4 = true := by decide +kernel

private theorem checked_fourth_3_2_2_0 : fourthCertificate 3 2 2 0 = true := by decide +kernel

private theorem checked_fourth_3_2_2_1 : fourthCertificate 3 2 2 1 = true := by decide +kernel

private theorem checked_fourth_3_2_2_2 : fourthCertificate 3 2 2 2 = true := by decide +kernel

private theorem checked_fourth_3_2_2_3 : fourthCertificate 3 2 2 3 = true := by decide +kernel

private theorem checked_triple_3_2_2 : tripleCertificate 3 2 2 = true := by
  apply joinFourth
  intro h
  refine checkedFourthRow (limit := 4) (by decide +kernel) ?_ h
  intro x hx
  interval_cases x
  · exact checked_fourth_3_2_2_0
  · exact checked_fourth_3_2_2_1
  · exact checked_fourth_3_2_2_2
  · exact checked_fourth_3_2_2_3

private theorem checked_triple_3_2_3 : tripleCertificate 3 2 3 = true := by decide +kernel

private theorem checked_triple_3_2_4 : tripleCertificate 3 2 4 = true := by decide +kernel

private theorem checked_triple_3_2_5 : tripleCertificate 3 2 5 = true := by decide +kernel

private theorem checked_triple_3_2_6 : tripleCertificate 3 2 6 = true := by decide +kernel

end Erdos273

open Erdos273

theorem solution :
    (fourthCertificate 3 2 1 2 = true) ∧
    (fourthCertificate 3 2 1 3 = true) ∧
    (fourthCertificate 3 2 1 4 = true) ∧
    (tripleCertificate 3 2 2 = true) ∧
    (tripleCertificate 3 2 3 = true) ∧
    (tripleCertificate 3 2 4 = true) ∧
    (tripleCertificate 3 2 5 = true) ∧
    (tripleCertificate 3 2 6 = true) :=
  ⟨Erdos273.checked_fourth_3_2_1_2, Erdos273.checked_fourth_3_2_1_3, Erdos273.checked_fourth_3_2_1_4, Erdos273.checked_triple_3_2_2, Erdos273.checked_triple_3_2_3, Erdos273.checked_triple_3_2_4, Erdos273.checked_triple_3_2_5, Erdos273.checked_triple_3_2_6⟩
