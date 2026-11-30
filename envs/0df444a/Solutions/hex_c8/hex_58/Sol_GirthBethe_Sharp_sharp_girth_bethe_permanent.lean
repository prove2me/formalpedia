-- Prove2me | solution 1 for GirthBethe.Sharp.sharp_girth_bethe_permanent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:29.634015+00:00
-- url     : https://prove2.me/submissions/3b25b644-0198-405c-b611-bad128008800

import Theorems.hex_21.hex_ba.Thm_GirthBethe_Sharp_gurvits_lower_bound
import Theorems.hex_ec.hex_78.Thm_GirthBethe_Sharp_permanent_upper_bound_girth
import Theorems.hex_8e.hex_88.Thm_GirthBethe_Sharp_cycle_union_sharpness

open Finset
open GirthBethe.Sharp

theorem solution (n : ℕ) (hn : 0 < n) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) →
        (g : ℕ∞) ≤ (supportGraph A).egirth →
        bethe A ≤ A.permanent ∧
          A.permanent ≤ (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A) ∧
      (g ∣ 2 * n →
        (∃ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A ∧
            IsDisjointUnionOfCycles (supportGraph A) g) ∧
          ∀ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A →
            IsDisjointUnionOfCycles (supportGraph A) g →
            A.permanent = (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A) :=
  ⟨fun A hA hgirth => ⟨gurvits_lower_bound n hn A hA,
      permanent_upper_bound_girth n hn g hg hg4 A hA hgirth⟩,
    fun hdvd => cycle_union_sharpness n hn g hg hg4 hdvd⟩
