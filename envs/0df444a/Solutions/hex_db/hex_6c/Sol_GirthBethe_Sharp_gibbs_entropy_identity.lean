-- Prove2me | solution 1 for GirthBethe.Sharp.gibbs_entropy_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:27:33.883314+00:00
-- url     : https://prove2.me/submissions/004fd3ed-3a3b-41c6-937e-9d78be8b9684

import Mathlib
import Definitions.hex_a3.hex_20.Def_FuchsThesis_Types_entropy

open Finset

theorem solution {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∑ y, w y) :
    FuchsThesis.Types.entropy (fun x => w x / ∑ y, w y) =
      Real.log (∑ y, w y) - ∑ x, (w x / ∑ y, w y) * Real.log (w x) := by
  set Z := ∑ y, w y with hZdef
  have hsum : ∑ x, w x / Z = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  have key : ∀ x, Real.negMulLog (w x / Z) = (w x / Z) * Real.log Z - (w x / Z) * Real.log (w x) := by
    intro x
    rcases (hw x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.negMulLog, Real.log_div hpos.ne' hZ.ne']; ring
  unfold FuchsThesis.Types.entropy
  simp only [key, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
