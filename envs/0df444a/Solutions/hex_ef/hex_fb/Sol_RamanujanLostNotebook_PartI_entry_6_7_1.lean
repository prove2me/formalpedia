-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_7_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:47.445546+00:00
-- url     : https://prove2.me/submissions/6470f4fd-c8db-4005-a645-48e4907e47dc

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_46.hex_3e.Def_RNotes_P2M_PartI_entry_6_7_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_7_1`

Title: Product transformation of a squared-denominator series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.7.1, p. 169, eq. (6.7.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1)) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => a ^ n * q ^ n / qPoch q q n ^ 2) ∧
    (∑' n : ℕ, a ^ n * q ^ (n * (n + 1)) / qPoch q q n ^ 2) =
      qPochInf (a * q) q * (∑' n : ℕ, a ^ n * q ^ n / qPoch q q n ^ 2) := by
  have hV_abs := v_summable_norm a q hq haq
  have hG_abs := g_summable_norm a q hq haq
  have hsum1 : Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1)) / qPoch q q n ^ 2) :=
    (Summable.of_norm hV_abs).congr (fun n => v_mul_pow_eq a q hq n)
  have hsum2 : Summable (fun n : ℕ => a ^ n * q ^ n / qPoch q q n ^ 2) :=
    (Summable.of_norm hG_abs).congr (fun n => g_mul_pow_eq a q hq n)
  refine ⟨hsum1, hsum2, ?_⟩
  rw [← main_identity a q hq haq]
  congr 1
  apply tsum_congr
  intro n
  exact g_mul_pow_eq a q hq n
