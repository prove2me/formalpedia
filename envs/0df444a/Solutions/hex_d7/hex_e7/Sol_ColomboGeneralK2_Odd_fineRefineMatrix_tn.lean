-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fineRefineMatrix_tn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:18.737608+00:00
-- url     : https://prove2.me/submissions/02db893d-d6b6-4695-9fce-11b935f09345

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_b8.hex_91.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_submatrix
import Theorems.hex_3c.hex_96.Thm_ColomboGeneralK2_Odd_refineList_isTotallyNonnegative
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
import Theorems.hex_4f.hex_d0.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_transpose_iff


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    IsTotallyNonnegative (fineRefineMatrix D x) := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  have htn := refineList_isTotallyNonnegative (sampleInsertions x) D.openKnot D.openKnot_mono (m - 2)
  have hC : 3 * m - 1 + 2 * m * (m - 1) = 4 * m - 2 + (sampleInsertions x).length - (m - 2) - 1 := by
    have hlen := sampleInsertions_length x
    have hm := D.hm
    have hm2 : (m - 2) + 1 = m - 1 := by omega
    omega
  have hR : 3 * m - 1 = 4 * m - 2 - (m - 2) - 1 := by
    have hm := D.hm
    have hm2 : (m - 2) + 1 = m - 1 := by omega
    omega
  have htranspose : fineRefineMatrix D x =
      (Matrix.transpose (refineList (sampleInsertions x) D.openKnot (m - 2))).submatrix
        (finCastShuffleEmb hC) (finCastShuffleEmb hR) := by
    ext j i
    unfold fineRefineMatrix
    rfl
  rw [htranspose]
  exact isTotallyNonnegative_submatrix
    (Matrix.transpose (refineList (sampleInsertions x) D.openKnot (m - 2)))
    (finCastShuffleEmb hC) (finCastShuffleEmb hR)
    ((isTotallyNonnegative_transpose_iff (refineList (sampleInsertions x) D.openKnot (m - 2))).mpr htn)
end ColomboGeneralK2.Odd
