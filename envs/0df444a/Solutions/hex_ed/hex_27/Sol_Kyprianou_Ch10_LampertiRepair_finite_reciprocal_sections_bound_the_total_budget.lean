-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_reciprocal_sections_bound_the_total_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:20:35.594415+00:00
-- url     : https://prove2.me/submissions/c5621dfa-08f8-4bf6-af27-101bdb66030f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (f : Time → ℝ) (u : Time)
    (h : ∀ t : Time, Clock.reciprocal (fun s (_ : Unit) => f s) () t ≤ (u : Mass)) :
    (∫⁻ r in Ioi (0 : ℝ), Clock.positiveReciprocal (f (Real.toNNReal r))) ≤ (u : Mass) := by
  let S (n : ℕ) := Icc (0 : ℝ) (n : ℝ)
  let g (r : ℝ) := Clock.positiveReciprocal (f (Real.toNNReal r))
  have hs : Ioi (0 : ℝ) ⊆ ⋃ n, S n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, ⟨le_of_lt hx, hn.le⟩⟩
  have hd : Directed (· ⊆ ·) S := by
    intro n m
    exact ⟨max n m, Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_left _ _)),
      Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_right _ _))⟩
  refine (lintegral_mono_set hs).trans ?_
  rw [setLIntegral_iUnion_of_directed g hd]
  refine iSup_le fun n => ?_
  simpa only [Clock.reciprocal,NNReal.coe_natCast,S,g] using h (n : Time)

