-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T12:57:05.895112+00:00
-- url     : https://prove2.me/submissions/660058d9-f1e5-4f3c-a24b-ab8e7012b1a8

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_b`

Title: Zero v coefficient at index 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04V 4 = 0 := by
  let x : Polynomial ℤ := Polynomial.X
  have hs : Finset.Icc (1 : ℕ) 4 = ({1, 2, 3, 4} : Finset ℕ) := by
    decide
  have hfac : ch04ProductTrunc false 4 =
      (1 + x + x ^ 2 + x ^ 3 + x ^ 4) *
        (1 - x ^ 2) * (1 - x ^ 3) *
        (1 + x ^ 4 + x ^ 8 + x ^ 12 + x ^ 16) := by
    rw [ch04ProductTrunc, hs]
    norm_num [x, Finset.prod_insert, Finset.sum_range_succ,
      Finset.mem_insert, Finset.mem_singleton] <;> ring
  have hexpand : ch04ProductTrunc false 4 =
      1 + x - x ^ 3 - x ^ 6 - x ^ 7 + x ^ 8 + x ^ 9 -
        x ^ 10 - x ^ 11 + x ^ 12 + x ^ 13 - x ^ 14 - x ^ 15 +
        x ^ 16 + x ^ 17 - x ^ 18 - x ^ 19 - x ^ 22 + x ^ 24 + x ^ 25 := by
    rw [hfac]
    ring
  rw [ch04V, hexpand]
  norm_num [x, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
