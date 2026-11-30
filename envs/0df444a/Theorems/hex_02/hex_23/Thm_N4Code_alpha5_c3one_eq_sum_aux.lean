-- Prove2me | Theorems.hex_02.hex_23.Thm_N4Code_alpha5_c3one_eq_sum_aux
-- name    : N4Code.alpha5_c3one_eq_sum_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:44:29.742609+00:00
-- url     : https://prove2.me/theorems/022344a9-6c5b-4ec7-98d4-310bc984794e
-- title:
--   N4 Code: alpha5 c3one eq sum aux
-- statement:
--   α⁵(i) for |3| = 1 as the binomial sum over the w3 = w3v Y5 region
--   (paper eq. of1/eq. of3 first lines).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5294-L5409
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5294-L5409

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_c3one_eq_sum_aux {n : ℕ} (C : Code n) (t : Fin n) (i w3v : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (_htotal : totalCounts C {1, 3, 5, 6} = n)
    (hdist : ∀ y : Word n, Y5 C t y → (dCode C y = i ↔ w_i C 3 y = w3v))
    (hcond : ∀ y : Word n, Y5 C t y → w_i C 3 y = w3v →
      Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y))
    (hcond' : ∀ y : Word n, y t = true → w_i C 3 y = w3v →
      Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) → Y5 C t y) :
    alpha5 C t i =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCondC3one C w3v w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
