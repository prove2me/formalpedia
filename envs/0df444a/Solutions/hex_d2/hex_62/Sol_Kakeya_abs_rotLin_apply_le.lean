-- Prove2me | solution 1 for Kakeya.abs_rotLin_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:47:00.128433+00:00
-- url     : https://prove2.me/submissions/ea49cd07-078f-4a84-a2de-51a874a16862

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma rotLin_apply (θ : ℝ) (x : Fin 2 → ℝ) :
    rotLin θ x = ![Real.cos θ * x 0 + Real.sin θ * x 1,
                   -Real.sin θ * x 0 + Real.cos θ * x 1] := by
  rw [rotLin, Matrix.toLin'_apply]
  ext i; fin_cases i <;>
    simp [rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/


lemma solution (θ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    |rotLin θ w i| ≤ |w 0| + |w 1| := by
  have key : ∀ c s x y : ℝ, |c| ≤ 1 → |s| ≤ 1 → |c * x + s * y| ≤ |x| + |y| := by
    intro c s x y hc hs
    calc |c * x + s * y| ≤ |c * x| + |s * y| := abs_add_le _ _
      _ = |c| * |x| + |s| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |x| + 1 * |y| := add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      _ = |x| + |y| := by ring
  rw [rotLin_apply]
  fin_cases i
  · simpa [Matrix.cons_val_zero] using
      key (Real.cos θ) (Real.sin θ) (w 0) (w 1) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  · simpa [Matrix.cons_val_one, Matrix.head_cons] using
      key (-Real.sin θ) (Real.cos θ) (w 0) (w 1) (by simpa using Real.abs_sin_le_one θ)
        (Real.abs_cos_le_one θ)
