-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_4_4_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:22:29.721029+00:00
-- url     : https://prove2.me/submissions/f11eb708-ffd1-4f6c-90e0-734b8f17e740

import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_e1.hex_9f.Def_RNotes_P2M_PartI_entry_4_4_2_h_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_4_4_1`

Title: Unilateral Lambert transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Lemma 4.4.1, p. 117, eq. (4.4.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    (∀ n : ℕ, 1 - q ^ (5 * n + j) ≠ 0) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm j q (n : ℤ)) ∧
    HasSum (fun n : ℕ => q ^ (j * n) / (1 - q ^ (5 * n + j)))
      (∑' n : ℕ, ch04QuadraticLambertTerm j q (n : ℤ)) := by
  refine ⟨?_, e442h_quad_summable q hq j hj, e442h_lambert q hq j hj⟩
  intro n
  exact e442h_one_sub_ne _ (e442h_norm_pow_lt q hq (N := 5 * n + j) (by omega))
