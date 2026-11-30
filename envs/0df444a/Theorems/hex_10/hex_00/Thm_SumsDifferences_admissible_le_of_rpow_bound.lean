-- Prove2me | Theorems.hex_10.hex_00.Thm_SumsDifferences_admissible_le_of_rpow_bound
-- name    : SumsDifferences.admissible_le_of_rpow_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:35.592704+00:00
-- url     : https://prove2.me/theorems/1000cd3e-cd23-4738-9c98-afc9cfbfc179
-- title:
--   Sums Differences: admissible le of rpow bound
-- statement:
--   **Reduction to `K = 2`** (Lemma 2.1): an inequality `|A-B| ≤ C |A+B|^r` valid on the whole
--   window `|A+B| ≤ 2|A|` forces every admissible exponent to be at most `r`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L24-L67
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L24-L67

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences

theorem SumsDifferences.admissible_le_of_rpow_bound {θ r C : ℝ} (hC : 0 < C)
    (hbound : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → (#(A + B) : ℝ) ≤ 2 * #A →
      (#(A - B) : ℝ) ≤ C * (#(A + B) : ℝ) ^ r)
    (h : Admissible θ) : θ ≤ r := by sorry
