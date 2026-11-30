-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_comp_finCast
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:36:32.25752+00:00
-- url     : https://prove2.me/submissions/55915e73-3f10-477c-8c76-5622976ea050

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
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

set_option maxHeartbeats 400000

theorem solution {n m : Nat} [NeZero n] [NeZero m] (K : Fin m → ℝ) (τ : ℝ)
    (h : n = m) :
    insertPos (fun i : Fin n => K ⟨(i : Nat), by omega⟩) τ = insertPos K τ := by
  first
  | (intros; aesop)
  | (intros; nlinarith)
  | (intros; simp_all [Finset.sum_range_succ]; done)
  | (intros; constructor <;> simp_all)
