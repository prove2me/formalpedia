-- Prove2me | solution 1 for Erdos273.reciprocal_prefixes_06
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:14:59.29449+00:00
-- url     : https://prove2.me/submissions/50f0385c-2510-4a44-aa41-1994707801fa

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

private theorem checkedTripleRow {e f limit : Nat}
    (h : ¬2^e * 3^f * 5^limit < certificateBound)
    (hc : ∀ g : Nat, g < limit → tripleCertificate e f g = true)
    (g : Nat) : tripleCertificate e f g = true := by
  by_cases hg : g < limit
  · exact hc g hg
  · have hmon := Nat.mul_le_mul_left (2^e * 3^f)
      (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_of_not_gt hg))
    simp [tripleCertificate, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem joinTriples {e f : Nat} (hc : ∀ g : Nat, tripleCertificate e f g = true) :
    pairCertificate e f = true := by
  change (if 2^e * 3^f < certificateBound then
    checkedScan (trialBases.drop 2) (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) else true) = true
  split
  · change (if stopAt 5 (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) then true else
      ((List.range 22).takeWhile (fun g => 2^e * 3^f * 5^g < certificateBound)).all
        (fun g => checkedScan (trialBases.drop 3) (2^e * 3^f * 5^g)
          ((sigmaFor 2 e * sigmaFor 3 f) * sigmaFor 5 g)
          (buildDivisors (buildDivisors (buildDivisors [1] 2 e) 3 f) 5 g))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro g hg
      have ht : 2^e * 3^f * 5^g < certificateBound :=
        of_decide_eq_true (takeWhile_sound hg).2
      simpa [tripleCertificate, ht] using hc g
  · rfl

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

private theorem checked_triple_3_4_0 : tripleCertificate 3 4 0 = true := by decide +kernel

private theorem checked_fourth_3_4_1_0 : fourthCertificate 3 4 1 0 = true := by decide +kernel

private theorem checked_fourth_3_4_1_1 : fourthCertificate 3 4 1 1 = true := by decide +kernel

private theorem checked_fourth_3_4_1_2 : fourthCertificate 3 4 1 2 = true := by decide +kernel

private theorem checked_fourth_3_4_1_3 : fourthCertificate 3 4 1 3 = true := by decide +kernel

private theorem checked_triple_3_4_1 : tripleCertificate 3 4 1 = true := by
  apply joinFourth
  intro h
  refine checkedFourthRow (limit := 4) (by decide +kernel) ?_ h
  intro x hx
  interval_cases x
  · exact checked_fourth_3_4_1_0
  · exact checked_fourth_3_4_1_1
  · exact checked_fourth_3_4_1_2
  · exact checked_fourth_3_4_1_3

private theorem checked_triple_3_4_2 : tripleCertificate 3 4 2 = true := by decide +kernel

private theorem checked_triple_3_4_3 : tripleCertificate 3 4 3 = true := by decide +kernel

private theorem checked_triple_3_4_4 : tripleCertificate 3 4 4 = true := by decide +kernel

private theorem checked_triple_3_4_5 : tripleCertificate 3 4 5 = true := by decide +kernel

private theorem checked_pair_3_4 : pairCertificatePublic 3 4 = true := by
  apply joinTriples
  intro g
  refine checkedTripleRow (limit := 6) (by decide +kernel) ?_ g
  intro x hx
  interval_cases x
  · exact checked_triple_3_4_0
  · exact checked_triple_3_4_1
  · exact checked_triple_3_4_2
  · exact checked_triple_3_4_3
  · exact checked_triple_3_4_4
  · exact checked_triple_3_4_5

private theorem checked_pair_3_5 : pairCertificatePublic 3 5 = true := by decide +kernel

private theorem checked_pair_3_6 : pairCertificatePublic 3 6 = true := by decide +kernel

private theorem checked_pair_3_7 : pairCertificatePublic 3 7 = true := by decide +kernel

private theorem checked_pair_3_8 : pairCertificatePublic 3 8 = true := by decide +kernel

private theorem checked_pair_3_9 : pairCertificatePublic 3 9 = true := by decide +kernel

private theorem checked_pair_3_10 : pairCertificatePublic 3 10 = true := by decide +kernel

private theorem checked_pair_3_11 : pairCertificatePublic 3 11 = true := by decide +kernel

private theorem checked_pair_4_0 : pairCertificatePublic 4 0 = true := by decide +kernel

private theorem checked_pair_4_1 : pairCertificatePublic 4 1 = true := by decide +kernel

end Erdos273

open Erdos273

theorem solution :
    (pairCertificatePublic 3 4 = true) ∧
    (pairCertificatePublic 3 5 = true) ∧
    (pairCertificatePublic 3 6 = true) ∧
    (pairCertificatePublic 3 7 = true) ∧
    (pairCertificatePublic 3 8 = true) ∧
    (pairCertificatePublic 3 9 = true) ∧
    (pairCertificatePublic 3 10 = true) ∧
    (pairCertificatePublic 3 11 = true) ∧
    (pairCertificatePublic 4 0 = true) ∧
    (pairCertificatePublic 4 1 = true) :=
  ⟨Erdos273.checked_pair_3_4, Erdos273.checked_pair_3_5, Erdos273.checked_pair_3_6, Erdos273.checked_pair_3_7, Erdos273.checked_pair_3_8, Erdos273.checked_pair_3_9, Erdos273.checked_pair_3_10, Erdos273.checked_pair_3_11, Erdos273.checked_pair_4_0, Erdos273.checked_pair_4_1⟩
