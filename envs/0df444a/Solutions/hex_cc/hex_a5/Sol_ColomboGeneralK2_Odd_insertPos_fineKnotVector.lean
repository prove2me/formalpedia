-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_fineKnotVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:46.618025+00:00
-- url     : https://prove2.me/submissions/b1b4b713-4458-4fcd-885f-5bbc284a5e71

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
import Theorems.hex_c3.hex_1b.Thm_ColomboGeneralK2_Odd_insertPos_comp_finCast
import Theorems.hex_54.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_insertList
import Theorems.hex_49.hex_18.Thm_ColomboGeneralK2_Odd_sampleInsertions_count_lt
import Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono


set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (r : Fin (2 * m)) :
    insertPos (fineKnotVector D x) (x r) = fineSampleAnchor D x r := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  letI : NeZero (4 * m - 2 + (sampleInsertions x).length) := ⟨by have hm := D.hm; omega⟩
  letI : NeZero (4 * m - 2 + 2 * m * (m - 1)) := ⟨by have hm := D.hm; omega⟩
  unfold fineSampleAnchor fineKnotVector
  rw [insertPos_comp_finCast (insertList (sampleInsertions x) D.openKnot) (x r)
    (by rw [sampleInsertions_length x] : 4 * m - 2 + 2 * m * (m - 1) = 4 * m - 2 + (sampleInsertions x).length)]
  rw [insertPos_insertList D.openKnot_mono (sampleInsertions x) (x r)]
  rw [sampleInsertions_count_lt x hx r]
end ColomboGeneralK2.Odd
