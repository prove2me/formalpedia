-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_diagonal_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:05.010648+00:00
-- url     : https://prove2.me/submissions/8959c6ff-308d-414c-86f9-4b93f1cdd541

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_41.hex_d1.Thm_ColomboGeneralK2_Odd_perm_prefix_cross
import Theorems.hex_2a.hex_9f.Thm_ColomboGeneralK2_Odd_perm_suffix_cross

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c k : Nat} {M : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport M)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (t : Fin k)
    (hout : rows t < S.lo (cols t) ∨ S.hi (cols t) < rows t) :
    matrixMinor M rows cols = 0 := by
  rw [matrixMinor, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ hσ
  apply mul_eq_zero_of_right
  rcases hout with htooHigh | htooLow
  · obtain ⟨i, hti, hσit⟩ := perm_suffix_cross σ t
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply S.entry_zero
    left
    exact lt_of_le_of_lt (rows.monotone hσit)
      (lt_of_lt_of_le htooHigh (S.lo_mono (cols.monotone hti)))
  · obtain ⟨i, hit, htσi⟩ := perm_prefix_cross σ t
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply S.entry_zero
    right
    exact lt_of_le_of_lt (S.hi_mono (cols.monotone hit))
      (lt_of_lt_of_le htooLow (rows.monotone htσi))
end ColomboGeneralK2.Odd
