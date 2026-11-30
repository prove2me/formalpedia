-- Prove2me | Theorems.hex_10.hex_a5.Thm_N4Code_alpha5_c3one_le_of4
-- name    : N4Code.alpha5_c3one_le_of4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:37.023597+00:00
-- url     : https://prove2.me/theorems/10a564fb-d698-4a95-aa68-76dcf80e94b7
-- title:
--   N4 Code: alpha5 c3one le of4
-- statement:
--   α⁵(n/2) ≤ the eq:of4 binomial sum (w1′ = |1|−w1+1 reindexed to w1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5880-L6000
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L5880-L6000

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_c3one_le_of4 {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hodd5 : Odd (count C 5)) :
    alpha5 C t (n / 2) ≤
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 + 3 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 + 2 ≤ count C 1 + count C 6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
              Nat.choose (count C 6) w6
          else 0 := by sorry
