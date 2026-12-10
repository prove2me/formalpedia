-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_4_2_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T13:03:36.080375+00:00
-- url     : https://prove2.me/submissions/d5e41cf9-72e3-44fa-9aa1-7fac0d487f73

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_a`

Title: Zero u coefficient at index 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    ch04U 3 = 0 := by
  let X : Polynomial ℤ := Polynomial.X
  have hI : Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hR : Finset.range (3 + 1) = ({0, 1, 2, 3} : Finset ℕ) := by decide
  have hp : ch04ProductTrunc true 3 =
      1 - X + X ^ 2 + X ^ 6 - X ^ 7 + X ^ 9 - X ^ 10 - X ^ 14 + X ^ 15 - X ^ 16 := by
    norm_num [ch04ProductTrunc, hI, hR, Finset.prod_insert, Finset.sum_insert, X] <;> ring
  unfold ch04U
  rw [hp]
  norm_num [X, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
