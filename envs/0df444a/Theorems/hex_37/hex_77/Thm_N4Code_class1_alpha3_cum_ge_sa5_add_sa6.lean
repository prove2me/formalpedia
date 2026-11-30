-- Prove2me | Theorems.hex_37.hex_77.Thm_N4Code_class1_alpha3_cum_ge_sa5_add_sa6
-- name    : N4Code.class1_alpha3_cum_ge_sa5_add_sa6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:53.317049+00:00
-- url     : https://prove2.me/theorems/37778fa1-01ec-4d8d-a07d-a48e46c901ee
-- title:
--   N4 Code: class1 alpha3 cum ge sa5 add sa6
-- statement:
--   Σ_{i=1..d} α³(i) ≥ the sum of the eq:sa_5 and eq:sa_6 binomial sums:
--   the w₃ = 1 and w₃ = 0 region words are disjoint subsets of the Y3 words with
--   dCode ≤ d, so their counts add and stay below the cumulative count.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6406-L6587
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6406-L6587

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha3_cum_ge_sa5_add_sa6 {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (_hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd5 : Odd (count C 5))
    (hd : n / 2 + 1 ≤ d) :
    (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
            Nat.choose (count C 6) w6
        else 0) +
      (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 + 1 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 + 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 - 1) / 2) *
            Nat.choose (count C 6) w6
        else 0) ≤
      (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) := by sorry
