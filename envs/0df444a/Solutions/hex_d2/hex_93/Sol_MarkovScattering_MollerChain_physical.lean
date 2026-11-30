-- Prove2me | solution 1 for MarkovScattering.MollerChain.physical
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:26:13.458313+00:00
-- url     : https://prove2.me/submissions/852a0590-61f2-47b4-b5d0-68ed5590d98c

import Theorems.hex_b9.hex_18.Thm_MarkovScattering_MollerChain_nonneg_iff
import Definitions.hex_33.hex_b3.Def_MarkovScattering_MollerKernel
open MarkovScattering.MollerChain MarkovScattering.MollerChain.State
theorem sum_state (f : State → ℝ) : ∑ x, f x = f empty + f word1 + f word2 := by
  have : (Finset.univ : Finset State) = {empty, word1, word2} := by
    ext x; cases x <;> simp
  rw [this]; simp [add_assoc]

/-- Definition 1: for `C ≠ 0` every row of `Q` sums to `1`. -/
theorem rowSum (y1 y2 : ℝ) (_h : y1 + y2 ≠ 0) (x : State) : ∑ y, Q y1 y2 x y = 1 := by
  rw [sum_state]; cases x <;> simp [Q]
  ring

theorem solution (s t u : ℝ) (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    (-t) + (-u) = s ∧ (∀ x y, 0 ≤ Q (-t) (-u) x y) ∧ (∀ x, ∑ y, Q (-t) (-u) x y = 1) ∧
      T (-t) (-u) - 1 = s ^ 2 / (t * u) := by
  have hC : (-t) + (-u) = s := by linarith
  have hp : 0 < (-t) * (-u) := by nlinarith
  refine ⟨hC, ?_, ?_, ?_⟩
  · exact (nonneg_iff _ _ (by rw [hC]; linarith)).2 hp.le
  · exact rowSum _ _ (by rw [hC]; linarith)
  · subst hC; simp only [T]; ring
