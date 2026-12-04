-- Prove2me | solution 1 for LefebvreLemmas.ineq_cos_le_quartic
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:42.771677+00:00
-- url     : https://prove2.me/submissions/50c11170-f29a-4a44-aba1-a2cf980c46fd

import Mathlib

set_option autoImplicit false

private lemma key (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
      (-t + t ^ 3 / 6 + Real.sin t) t := by
    intro t
    have h2 := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 t).div_const 24) |>.sub (Real.hasDerivAt_cos t)
    exact h2.congr_deriv (by ring)
  have hm : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -t + t ^ 3 / 6 + Real.sin t)
      (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_)
    rw [interior_Ici] at ht
    have := Real.sin_ge_sub_cube (le_of_lt ht)

    linarith
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp at this
  linarith

theorem solution (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have h := key (-x) (by linarith)
    rw [Real.cos_neg] at h
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [e2, e4] at h
    exact h
