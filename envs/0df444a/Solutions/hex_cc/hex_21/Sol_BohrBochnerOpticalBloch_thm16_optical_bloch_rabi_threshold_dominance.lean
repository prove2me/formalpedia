-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm16_optical_bloch_rabi_threshold_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:09.113077+00:00
-- url     : https://prove2.me/submissions/973c4ccb-3f9f-429e-9888-23aff62d5cce

import Mathlib

theorem solution (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) (hle : gu <= gd) :
    let c1 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    let c2 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (gd * gd + 2 * gd * gu + 3 * gu * gu)
    c2 - c1 = 4 * Om * Om * (gd - gu) * (gd + gu) /\ 0 <= c2 - c1 := by
  intro c1 c2
  have e : c2 - c1 = 4 * Om * Om * (gd - gu) * (gd + gu) := by simp only [c1, c2]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : 0 ≤ gd - gu := by linarith
  have h2 : 0 ≤ gd + gu := by linarith
  have := mul_nonneg (mul_nonneg (mul_self_nonneg Om) h1) h2
  nlinarith
