-- Prove2me | solution 1 for Kakeya.sum_Ico_f_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:55:43.889764+00:00
-- url     : https://prove2.me/submissions/2a7106a2-708f-48bc-9964-eafc2c931328

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution (i N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 N, 0 ≤ f k) :
    ∑ j ∈ Finset.Ico (i + 1) N, f (j - i) ≤ ∑ k ∈ Finset.Icc 1 N, f k := by
  have hinj : Set.InjOn (fun j : ℕ => j - i) ↑(Finset.Ico (i + 1) N) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    simp only at hab
    omega
  have hsub : (Finset.Ico (i + 1) N).image (fun j : ℕ => j - i) ⊆ Finset.Icc 1 N := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_Ico] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    simp only [Finset.mem_Icc]
    omega
  calc ∑ j ∈ Finset.Ico (i + 1) N, f (j - i)
      = ∑ k ∈ (Finset.Ico (i + 1) N).image (fun j : ℕ => j - i), f k :=
        (Finset.sum_image (f := f) (g := fun j : ℕ => j - i) (s := Finset.Ico (i + 1) N)
          hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hf k hk)
