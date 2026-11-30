-- Prove2me | Theorems.hex_27.hex_d1.Thm_N4Code_alpha3_cumulative_eq_threshold_AB
-- name    : N4Code.alpha3_cumulative_eq_threshold_AB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:59:05.516258+00:00
-- url     : https://prove2.me/theorems/27d1e14a-7c0a-5869-83e7-bf01cd8e3e4e
-- title:
--   N4 Code: alpha3 cumulative eq threshold AB
-- statement:
--   The cumulative α³ sum is exactly the weight-sum over both Y3 branches
--   (`Y3WeightCondA ∨ Y3WeightCondB` with `dRow2 ≤ d`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1698-L1758
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1698-L1758

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha3_cumulative_eq_threshold_AB {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) =
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if (Y3WeightCondA C w3 w5 w6 ∨ Y3WeightCondB C w3 w5 w6) ∧
                dRow2Le C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
