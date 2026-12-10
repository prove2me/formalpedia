-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_coset_rigidity_dichotomy_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:12:43.468564+00:00
-- url     : https://prove2.me/submissions/1f5c6192-0e7f-4c5a-a127-1129640ec57a

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
import Theorems.hex_4c.hex_09.Thm_GoodSlopesFiniteRingsCore_sumList_le_pred_if_zero_mem

open GoodSlopesFiniteRingsCore

theorem solution (q M : Nat) (hq : 1 ≤ q) (xs : List Nat)
    (hlen : xs.length = q)
    (hle : ∀ x ∈ xs, x ≤ M)
    (hdich : (0 ∈ xs) ∨ (∀ x ∈ xs, q * x ≤ (q - 1) * M)) :
    sumList xs ≤ (q - 1) * M := by
  cases hdich with
  | inl hzero =>
    have h := sumList_le_pred_if_zero_mem xs M hle hzero
    rw [hlen] at h
    exact h
  | inr hcap =>
    have hqsum : q * sumList xs ≤ xs.length * ((q - 1) * M) := by
      clear hlen hle
      induction xs with
      | nil => simp [sumList]
      | cons a t ih =>
        simp only [sumList, List.length_cons]
        rw [Nat.mul_add]
        have ha : q * a ≤ (q - 1) * M := hcap a (List.mem_cons_self ..)
        have ht : q * sumList t ≤ t.length * ((q - 1) * M) :=
          ih (fun x hx => hcap x (List.mem_cons_of_mem a hx))
        have hrhs : (t.length + 1) * ((q - 1) * M) = (q - 1) * M + t.length * ((q - 1) * M) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hrhs]
        exact Nat.add_le_add ha ht
    rw [hlen] at hqsum
    exact Nat.le_of_mul_le_mul_left hqsum hq
