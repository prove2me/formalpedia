-- Prove2me | solution 2 for LefebvreLemmas.ineq_log_le_sub_one_div_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:17.721519+00:00
-- url     : https://prove2.me/submissions/c511c4fd-2a4d-4b7c-aad9-c0ac2b5b5b0c

import Mathlib

set_option autoImplicit false

private lemma key (t : ℝ) (ht : 1 ≤ t) : 2 * Real.log t ≤ t - t⁻¹ := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => s - s⁻¹ - 2 * Real.log s)
      (1 - -(s ^ 2)⁻¹ - 2 * s⁻¹) s := by
    intro s hs
    exact ((hasDerivAt_id' s).sub (hasDerivAt_inv hs.ne')).sub
      ((Real.hasDerivAt_log hs.ne').const_mul 2)
  have hm : MonotoneOn (fun s => s - s⁻¹ - 2 * Real.log s) (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 1 - -(s ^ 2)⁻¹ - 2 * s⁻¹)
      (convex_Ici 1) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ici.1 hs]
      exact (hd s hs').continuousAt.continuousWithinAt
    · rw [interior_Ici] at hs
      have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ioi.1 hs]
      exact (hd s hs').hasDerivWithinAt
    · rw [interior_Ici] at hs
      have hs' : (0 : ℝ) < s := by linarith [Set.mem_Ioi.1 hs]
      have e : 1 - -(s ^ 2)⁻¹ - 2 * s⁻¹ = ((s - 1) / s) ^ 2 := by field_simp; ring
      simp only [e]
      positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp at this
  linarith

theorem solution (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - 1) / Real.sqrt x := by
  have ht : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
  have ht0 : 0 < Real.sqrt x := by linarith
  have hk := key (Real.sqrt x) ht
  rw [Real.log_sqrt (by linarith)] at hk
  have e : (x - 1) / Real.sqrt x = Real.sqrt x - (Real.sqrt x)⁻¹ := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    field_simp
    linarith
  rw [e]
  linarith
