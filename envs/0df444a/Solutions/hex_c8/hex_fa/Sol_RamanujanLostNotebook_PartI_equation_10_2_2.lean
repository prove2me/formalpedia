-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:36.388516+00:00
-- url     : https://prove2.me/submissions/0f663714-e9a8-4973-a7b3-21ac28433ed1

import Definitions.hex_3c.hex_3a.Def_RamanujanLostNotebook_PartI_ch10_ch10NuPoly
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_2`

Title: Recurrence for the first partial-sum numerator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (N : ℕ) (hN : 0 < N) :
    ch10NuPoly q 0 = 1 ∧
    ch10NuPoly q N =
      (1 - q ^ N) * ch10NuPoly q (N - 1) + q ^ (N ^ 2) := by
  constructor
  · simp [ch10NuPoly]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    simp only [Nat.succ_sub_one]
    unfold ch10NuPoly
    rw [show m.succ + 1 = (m + 1) + 1 by rfl, Finset.sum_range_succ]
    have hlast : Finset.Icc (m + 1 + 1) (m + 1) = (∅ : Finset ℕ) := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hlast, Finset.prod_empty, mul_one]
    apply congrArg (fun x : ℂ => x + q ^ ((m + 1) ^ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by
      have h := Finset.mem_range.mp hj
      omega
    have hset : Finset.Icc (j + 1) (m + 1) =
        insert (m + 1) (Finset.Icc (j + 1) m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc (j + 1) m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.prod_insert hnot]
    simp only [Nat.succ_eq_add_one, pow_succ]
    ring
