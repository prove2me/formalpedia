-- Prove2me | Theorems.hex_0b.hex_c2.Thm_N4Code_alpha3_cumulative_ge_threshold_B
-- name    : N4Code.alpha3_cumulative_ge_threshold_B
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:59:23.440795+00:00
-- url     : https://prove2.me/theorems/0bc2ddb2-a969-4ffd-acf5-71b4181ea7a3
-- title:
--   N4 Code: alpha3 cumulative ge threshold B
-- statement:
--   Cumulative α³ dominates its Y3 B-part, reindexed to a single triple sum
--   with the cumulative condition `dRow2 ≤ d` (paper `eq:110`, B case of
--   `eq:y3b`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1630-L1694
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1630-L1694

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha3_cumulative_ge_threshold_B {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥
      ∑ w3 ∈ Finset.Icc 0 (count C 3),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then
              Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by sorry
