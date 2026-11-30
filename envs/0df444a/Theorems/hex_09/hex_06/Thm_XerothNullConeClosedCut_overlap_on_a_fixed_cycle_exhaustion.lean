-- Prove2me | Theorems.hex_09.hex_06.Thm_XerothNullConeClosedCut_overlap_on_a_fixed_cycle_exhaustion
-- name    : XerothNullConeClosedCut.overlap_on_a_fixed_cycle_exhaustion
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-29T01:18:03.132164+00:00
-- url     : https://prove2.me/theorems/09066d9f-86bf-5997-a173-0980c683cdcf
-- title:
--   Different normalized responses along unions of the same fixed complete cycles
-- statement:
--   Fix r at least two. In the two-area model a cycle indexed by j carries one upper label j and r lower labels with parent j. A selected upper label has its lower partner present exactly when its parent floor(j/r) is selected. There is an increasing exhaustive sequence of nonempty finite cycle sets with exactly one selected parent per 1+r(n+1) selected indices in the nth set. Its matched fraction tends to zero, whereas each initial segment of cycles retains every partner. Both routes use the same cycle permutation. This is the counting step determining the different normalized responses of the model.
-- source:
--   Wang, From open gluing to closed amplitudes on the null cone, Theorem 2 (https://doi.org/10.5281/zenodo.24571102); Chandrasekaran arXiv:2611.34924v1, Sec. 5.2 and Appendix D.2; Candler, Finite Closure in Null-Cone Quantization (https://doi.org/10.5281/zenodo.24618332), Sec. 4.4. New same-permutation comparison.

import Mathlib

open Finset Filter Topology

theorem XerothNullConeClosedCut.overlap_on_a_fixed_cycle_exhaustion (r : ℕ) (hr : 2 ≤ r) :
    ∃ F : ℕ → Finset ℕ, Monotone F ∧ (∀ j, ∃ n, j ∈ F n) ∧
      (∀ n, 0 < (F n).card) ∧
      (∀ n, ((F n).filter (fun j => j / r ∈ F n)).card * (1 + r * (n+1)) = (F n).card) ∧
      Tendsto (fun n => (((F n).filter (fun j => j / r ∈ F n)).card : ℝ) / (F n).card) atTop (𝓝 0) ∧
      (∀ n, ((range n).filter (fun j => j / r ∈ range n)) = range n) := by sorry
