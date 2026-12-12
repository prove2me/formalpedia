-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.kantorovich_schweitzer_midpoint_bound_all_spectra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:27:15.002337+00:00
-- url     : https://prove2.me/submissions/a41d9163-7568-404f-ad86-1434bbcc0151

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_e0.hex_69.Thm_PEnergyVectorChromaticSharp_amgm_four_le_sq
import Theorems.hex_a8.hex_86.Thm_PEnergyVectorChromaticSharp_kantorovich_linear_sum
import Theorems.hex_9e.hex_3d.Thm_PEnergyVectorChromaticSharp_sumPow_nonneg

open PEnergyVectorChromaticSharp

theorem solution
    (smin smax : Int) (hsmin : 0 ≤ smin) (m : Nat) (ss : List Int)
    (hmem : ∀ s ∈ ss, smin ≤ s ∧ s ≤ smax) :
    4 * smin * smax * sumPow (2 * m) ss * sumPow (2 * m + 2) ss ≤
      (smin + smax) * (smin + smax) * (sumPow (2 * m + 1) ss * sumPow (2 * m + 1) ss) := by
  cases ss with
  | nil => simp only [sumPow, Int.mul_zero]; exact Int.le_refl 0
  | cons s0 tl0 =>
    have hs0 := hmem s0 (List.Mem.head tl0)
    have hsmax0 : 0 ≤ smax := Int.le_trans (Int.le_trans hsmin hs0.1) hs0.2
    have hlin := kantorovich_linear_sum smin smax hsmin m (s0 :: tl0) hmem
    have hsp0 := sumPow_nonneg smin hsmin (2 * m) (s0 :: tl0) (fun x hx => (hmem x hx).1)
    have hsp2 := sumPow_nonneg smin hsmin (2 * m + 2) (s0 :: tl0) (fun x hx => (hmem x hx).1)
    let A : Int := smin * smax * sumPow (2 * m) (s0 :: tl0)
    let B : Int := sumPow (2 * m + 2) (s0 :: tl0)
    let C : Int := (smin + smax) * sumPow (2 * m + 1) (s0 :: tl0)
    have hA0 : 0 ≤ A := Int.mul_nonneg (Int.mul_nonneg hsmin hsmax0) hsp0
    have hB0 : 0 ≤ B := hsp2
    have hAB0 : 0 ≤ A + B := Int.add_nonneg hA0 hB0
    have hC0 : 0 ≤ C := Int.le_trans hAB0 hlin
    have hfinal := Int.le_trans (amgm_four_le_sq A B) (Int.mul_le_mul hlin hlin hAB0 hC0)
    have eLHS : 4 * (A * B) = 4 * smin * smax * sumPow (2 * m) (s0 :: tl0) * sumPow (2 * m + 2) (s0 :: tl0) := by
      dsimp [A, B]; ac_rfl
    have eRHS : C * C =
        (smin + smax) * (smin + smax) * (sumPow (2 * m + 1) (s0 :: tl0) * sumPow (2 * m + 1) (s0 :: tl0)) := by
      dsimp [C]; ac_rfl
    rw [← eLHS, ← eRHS]; exact hfinal
