-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:26.183005+00:00
-- url     : https://prove2.me/submissions/b7dc3886-cdd5-4a45-b953-731fa32a3822

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {i : Fin n} (hi : (i : Nat) < insertPos K τ) : K i < τ := by
  by_contra hnot
  have hge : τ ≤ K i := le_of_not_gt hnot
  have hsub : Finset.univ.filter (fun j : Fin n => K j < τ) ⊆ Finset.Iio i := by
    intro j hj
    rw [Finset.mem_Iio, Fin.lt_def]
    have hjlt : K j < τ := (Finset.mem_filter.mp hj).2
    by_contra hji
    exact absurd (hjlt.trans_le hge) (not_lt.mpr (hK (Nat.le_of_not_lt hji)))
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iio] at hcard
  change insertPos K τ ≤ _ at hcard
  omega
