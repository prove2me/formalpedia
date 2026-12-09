-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_5_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:41:34.54042+00:00
-- url     : https://prove2.me/submissions/539ea695-2f14-4149-9289-52a9bdde3c55

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Theorems.hex_a0.hex_fd.Thm_RamanujanLostNotebook_PartI_entry_9_5_4
import Definitions.hex_71.hex_f5.Def_RNotes_PartI_Chapter09_Entry_9_2_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_5_3`

Title: Even-square alternating companion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.3, p. 238, eq. (9.5.2).
Follows from: `entry_9_5_4 (-q)`, reindexed term by term.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ n) / (qPoch (-q) (q ^ 2) (n + 1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ (((6 * n) * n) + (4 * n)))) * (1 + (q ^ ((4 * n) + 2))))) ∧
    (∑' n : ℕ, ((q ^ n) / (qPoch (-q) (q ^ 2) (n + 1)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ (((6 * n) * n) + (4 * n)))) * (1 + (q ^ ((4 * n) + 2))))) := by
  have hq' : ‖-q‖ < 1 := by simpa using hq
  obtain ⟨h1, h2, h3⟩ := entry_9_5_4 (-q) hq'
  have hL : (fun n : ℕ => (((-1 : ℂ)^n * (-q)^n) / qPoch (-q) ((-q)^2) (n+1))) =
      fun n : ℕ => q^n / qPoch (-q) (q^2) (n+1) := by
    funext n
    have hpow : (-q : ℂ)^n = (-1 : ℂ)^n * q^n := by
      rw [show -q = (-1:ℂ)*q by ring, mul_pow]
    have hsign : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by
      rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
      norm_num
    rw [show (-q : ℂ)^2 = q^2 by ring, hpow, ← mul_assoc, hsign, one_mul]
  have hR : (fun n : ℕ => (((-1 : ℂ)^n) * ((-q) ^ (((6*n)*n) + (4*n))) * (1 + (-q)^((4*n)+2)))) =
      fun n : ℕ => (((-1 : ℂ)^n) * (q ^ (((6*n)*n) + (4*n))) * (1 + (q ^ ((4*n)+2)))) := by
    funext n
    have he1 : Even (((6*n)*n) + 4*n) := ⟨3*n*n+2*n, by ring⟩
    have he2 : Even ((4*n)+2) := ⟨2*n+1, by ring⟩
    rw [he1.neg_pow, he2.neg_pow]
  refine ⟨h1.congr (fun n => congrFun hL n), h2.congr (fun n => congrFun hR n), ?_⟩
  rw [← hL, ← hR]
  exact h3
