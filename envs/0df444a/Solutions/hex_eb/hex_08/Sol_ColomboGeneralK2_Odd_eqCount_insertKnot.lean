-- Prove2me | solution 1 for ColomboGeneralK2.Odd.eqCount_insertKnot
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:23.562284+00:00
-- url     : https://prove2.me/submissions/b4d27b57-d1bc-41dc-b4d4-b7883e1bfd69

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

theorem solution {n : Nat} [NeZero n] (K : Fin n → ℝ) (σ τ : ℝ) :
    eqCount (insertKnot K σ) τ = eqCount K τ + (if σ = τ then 1 else 0) := by
  let p : Fin (n + 1) := ⟨insertPos K σ, Nat.lt_succ_of_le (insertPos_le K σ)⟩
  have hp : insertKnot K σ p = σ := by
    unfold insertKnot
    rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl]
  have hsucc : ∀ j : Fin n, insertKnot K σ (p.succAbove j) = K j := by
    intro j
    unfold Fin.succAbove insertKnot
    by_cases hj : j.castSucc < p
    · have hjval : (j : Nat) < insertPos K σ := hj
      rw [if_pos hj, dif_pos (by simpa using hjval)]
      rfl
    · rw [if_neg hj]
      have hjge : insertPos K σ ≤ (j : Nat) := not_lt.mp hj
      have h1 : ¬ (j.succ : Nat) < insertPos K σ := by
        change ¬ (j : Nat) + 1 < insertPos K σ; omega
      have h2 : (j.succ : Nat) ≠ insertPos K σ := by
        change (j : Nat) + 1 ≠ insertPos K σ; omega
      rw [dif_neg h1, dif_neg h2]
      exact congrArg K (Fin.ext (by simp))
  unfold eqCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ p]
  simp only [hp, hsucc]
  rw [Nat.add_comm]
