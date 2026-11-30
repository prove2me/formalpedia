-- Prove2me | Theorems.hex_0c.hex_0d.Thm_N4Code_alpha5_c3zero_eq_sum
-- name    : N4Code.alpha5_c3zero_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:34:14.110745+00:00
-- url     : https://prove2.me/theorems/0c0d599e-0b14-488c-ad89-4e23a8ad3376
-- title:
--   N4 Code: alpha5 c3zero eq sum
-- statement:
--   α⁵((n−1)/2) for |3| = 0 as the binomial sum over the Y5 weight region
--   (paper eq. alpha5i / eq. sa_2 first line, with the type-1 column t forced).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4084-L4176
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4084-L4176

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_c3zero_eq_sum {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (htotal : totalCounts C {1, 3, 5, 6} = n) :
    alpha5 C t ((n - 1) / 2) =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCondC3zero C w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
