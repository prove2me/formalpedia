-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.square_loss_exp_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:45:39.562894+00:00
-- url     : https://prove2.me/submissions/b3678592-77a2-418b-ac5d-5b121256b435

import Mathlib
import Definitions.hex_dd.hex_a2.Def_FoundationsRL_OnlineLearning_Losses

namespace EWVIIIExpConcave
open FoundationsRL.OnlineLearning

/-- Exp-concavity of the square loss at `η = 1/2` on `[0, 1]`. -/
theorem square_exp_concave_aux (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => Real.exp (-(1 / 2) * squareLoss u y)) := by
  have hf : ∀ u, HasDerivAt (fun u => Real.exp (-(1 / 2) * squareLoss u y))
      (-(u - y) * Real.exp (-(1 / 2) * squareLoss u y)) u := by
    intro u
    have h1 := (hasDerivAt_id' u).sub_const y
    have hg := ((h1.mul h1).const_mul (-(1 / 2) : ℝ)).exp
    have e : (fun u => Real.exp (-(1 / 2) * squareLoss u y)) =
        (fun u => Real.exp (-(1 / 2) * ((u - y) * (u - y)))) := by
      funext u; simp [squareLoss, sq]
    have hg' : HasDerivAt (fun u => Real.exp (-(1 / 2) * ((u - y) * (u - y)))) _ u := hg
    rw [e]
    convert hg' using 1
    rw [show squareLoss u y = (u - y) * (u - y) by simp [squareLoss, sq]]
    simp only [Pi.mul_apply]
    ring
  have hf' : ∀ u, HasDerivAt (fun u => -(u - y) * Real.exp (-(1 / 2) * squareLoss u y))
      (((u - y) ^ 2 - 1) * Real.exp (-(1 / 2) * squareLoss u y)) u := by
    intro u
    have h := ((hasDerivAt_id' u).sub_const y).neg.mul (hf u)
    have h' : HasDerivAt (fun u => -(u - y) * Real.exp (-(1 / 2) * squareLoss u y)) _ u := h
    convert h' using 1
    simp only [Pi.neg_apply]
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) ?_
    (fun u _ => (hf u).hasDerivWithinAt) (fun u _ => (hf' u).hasDerivWithinAt) ?_
  · exact (continuous_iff_continuousAt.2 fun u => (hf u).continuousAt).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    have h1 : (u - y) ^ 2 ≤ 1 := by
      obtain ⟨hu0, hu1⟩ := hu; obtain ⟨hy0, hy1⟩ := hy
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

end EWVIIIExpConcave

open FoundationsRL.OnlineLearning in
theorem solution (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a => Real.exp (-(1 / 2) * squareLoss a y)) :=
  EWVIIIExpConcave.square_exp_concave_aux y hy
