-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45RectangularMaxSubmartingaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:13:03.709907+00:00
-- url     : https://prove2.me/submissions/d4689e3c-ce54-4287-9a0c-881d3c5db577

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Use the maximum of a martingale and its negative to obtain the absolute-value submartingale; induct over the finite maximum using the supremum of two submartingales. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (S : ℕ → ℕ → Ω → ℝ)
    (h : ∀ j : ℕ, Martingale (fun i w => S i j w) F P)
    (m : ℕ) :
    Submartingale
      (fun i w => (Finset.range (m+1)).sup' Finset.nonempty_range_add_one
        (fun j => |S i j w|)) F P := by
  have habs (j : ℕ) : Submartingale (fun i w => |S i j w|) F P := by
    have eq : (fun i w => |S i j w|) =
        (fun i w => S i j w) ⊔ -(fun i w => S i j w) := by
      funext i w
      change |S i j w| = max (S i j w) (-S i j w)
      exact abs_eq_max_neg
    rw [eq]
    exact (h j).submartingale.sup (h j).neg.submartingale
  induction m with
  | zero =>
    have eq : (fun i w => (Finset.range (0+1)).sup' Finset.nonempty_range_add_one
        (fun j => |S i j w|)) = (fun i w => |S i 0 w|) := by
      funext i w
      simp
    rw [eq]
    exact habs 0
  | succ m ih =>
    have eq : (fun i w => (Finset.range (m+1+1)).sup' Finset.nonempty_range_add_one
        (fun j => |S i j w|)) =
        (fun i w => |S i (m+1) w|) ⊔
        (fun i w => (Finset.range (m+1)).sup' Finset.nonempty_range_add_one
          (fun j => |S i j w|)) := by
      funext i w
      change (Finset.range (m+1+1)).sup' _ (fun j => |S i j w|) =
        max |S i (m+1) w| ((Finset.range (m+1)).sup' _ (fun j => |S i j w|))
      have hr : Finset.range (m+1+1) = insert (m+1) (Finset.range (m+1)) := by
        ext j
        simp only [Finset.mem_range,Finset.mem_insert]
        omega
      apply le_antisymm
      · apply Finset.sup'_le
        intro j hj
        rw [hr,Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun j => |S i j w|) hj).trans (le_max_right _ _)
      · apply max_le
        · exact Finset.le_sup' (fun j => |S i j w|) (b := m+1)
            (Finset.mem_range.mpr (Nat.lt_succ_self (m+1)))
        · apply Finset.sup'_le
          intro j hj
          exact Finset.le_sup' (fun k => |S i k w|) (b := j)
            (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self (m+1))))
    rw [eq]
    exact (habs (m+1)).sup ih
