-- Prove2me | solution 1 for RevenueOrdered.Tightness.tightRevenue_sorted
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:10.316836+00:00
-- url     : https://prove2.me/submissions/1f34bd3c-d309-4669-823c-a9f150e57cc0

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Definitions.hex_5e.hex_ee.Def_RevenueOrdered_Tightness_ChoiceModel
import Definitions.hex_e4.hex_85.Def_RevenueOrdered_Tightness_RevenueOrdered
import Definitions.hex_95.hex_6d.Def_RevenueOrdered_Tightness_TightInstance

set_option autoImplicit false
set_option linter.unusedVariables false
open RevenueOrdered.Tightness in
theorem tbNum_be49 (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    numRevenues (tightRevenue k ε) = k := by
  have himg : revenueValues (tightRevenue k ε) =
      (Finset.Icc 1 k).image (fun j : ℕ => (ε ^ j)⁻¹) := by
    ext y
    simp only [revenueValues, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := x.property
      have h2 := x.val.1.isLt
      exact ⟨x.val.2.val, ⟨h1.1, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨(⟨k, by omega⟩, ⟨j, by omega⟩), hj1, hj2⟩, rfl⟩
  unfold numRevenues
  rw [himg, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : ε ^ a = ε ^ b := inv_injective hab
    exact pow_right_injective₀ hε (by linarith) h


open RevenueOrdered.Tightness in
theorem solution (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (∀ x : TightProduct k, 0 < tightRevenue k ε x) ∧
      ∃ h : numRevenues (tightRevenue k ε) = k,
        ∀ i : Fin k, sortedRevenue (tightRevenue k ε) (Fin.cast h.symm i) = (ε ^ (i.val + 1))⁻¹  := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    unfold tightRevenue
    positivity
  · have hnum := tbNum_be49 k ε hε hε2
    refine ⟨hnum, ?_⟩
    let f : Fin k → ℝ := fun i => (ε ^ (i.val + 1))⁻¹
    have hmem (i : Fin k) : f i ∈ revenueValues (tightRevenue k ε) := by
      let x : TightProduct k := ⟨(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
        ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), by simp⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hmono : StrictMono f := by
      intro a b hab
      dsimp only [f]
      rw [← inv_pow, ← inv_pow]
      exact pow_lt_pow_right₀ ((one_lt_inv₀ hε).mpr (by linarith)) (by simpa using hab)
    have heq := Finset.orderEmbOfFin_unique
      (s := revenueValues (tightRevenue k ε)) hnum hmem hmono
    intro i
    change (revenueValues (tightRevenue k ε)).orderEmbOfFin rfl (Fin.cast hnum.symm i) = f i
    rw [heq]
    apply Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr
    rfl
