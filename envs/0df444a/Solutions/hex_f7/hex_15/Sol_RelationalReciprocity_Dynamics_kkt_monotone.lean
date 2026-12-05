-- Prove2me | solution 1 for RelationalReciprocity.Dynamics.kkt_monotone
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:32:49.508413+00:00
-- url     : https://prove2.me/submissions/f6608d51-a606-4cbc-90c4-69e342bd3333

import Mathlib
import Definitions.hex_01.hex_ad.Def_RelationalReciprocity_Dynamics_Model

open RelationalReciprocity.Dynamics

theorem solution (P : RelationalReciprocity.Dynamics.Params) (hP : P.Standing) (hη : 0 < P.η)
    (lam : ℝ) (hlam : 0 ≤ lam) (hpos : 1 < P.η ^ 2 * P.θ ^ 3 * (1 + lam)) :
    HasDerivAt (kktWage P)
      ((P.η ^ 2 * P.θ ^ 3 * (1 + lam) - 1) / (2 * P.η ^ 3 * P.θ ^ 3 * (1 + lam) ^ 3)) lam ∧
    0 < (P.η ^ 2 * P.θ ^ 3 * (1 + lam) - 1) / (2 * P.η ^ 3 * P.θ ^ 3 * (1 + lam) ^ 3) ∧
    HasDerivAt (kktEffort P) (-1 / (2 * P.η * P.θ * (1 + lam) ^ 2)) lam ∧
    -1 / (2 * P.η * P.θ * (1 + lam) ^ 2) < 0 := by
  have hθ : 0 < P.θ := hP.1
  have hx : 0 < 1 + lam := by linarith
  have hxne : (1 + lam) ≠ 0 := hx.ne'
  have hc : 0 < P.η ^ 3 * P.θ ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun l : ℝ => 1 + l) 1 lam := by
      simpa using (hasDerivAt_id lam).const_add 1
    have hnum : HasDerivAt (fun l : ℝ => (P.η ^ 2 * P.θ ^ 3 * (1 + l) - 1) ^ 2)
        (2 * (P.η ^ 2 * P.θ ^ 3 * (1 + lam) - 1) * (P.η ^ 2 * P.θ ^ 3)) lam := by
      have h1 := ((hlin.const_mul (P.η ^ 2 * P.θ ^ 3)).sub_const 1).pow 2
      exact h1.congr_deriv (by push_cast; ring)
    have hden : HasDerivAt (fun l : ℝ => 4 * P.η ^ 3 * P.θ ^ 3 * (1 + l) ^ 2)
        (4 * P.η ^ 3 * P.θ ^ 3 * (2 * (1 + lam))) lam := by
      have h1 := (hlin.pow 2).const_mul (4 * P.η ^ 3 * P.θ ^ 3)
      exact h1.congr_deriv (by push_cast; ring)
    have hdne : 4 * P.η ^ 3 * P.θ ^ 3 * (1 + lam) ^ 2 ≠ 0 := by positivity
    have h := hnum.div hden hdne
    unfold kktWage
    refine h.congr_deriv ?_
    field_simp
    ring
  · have : 0 < P.η ^ 2 * P.θ ^ 3 * (1 + lam) - 1 := by linarith
    positivity
  · have hlin : HasDerivAt (fun l : ℝ => 1 + l) 1 lam := by
      simpa using (hasDerivAt_id lam).const_add 1
    have hnum : HasDerivAt (fun l : ℝ => 1 + P.η ^ 2 * P.θ ^ 3 * (1 + l))
        (P.η ^ 2 * P.θ ^ 3) lam := by
      simpa using (hlin.const_mul (P.η ^ 2 * P.θ ^ 3)).const_add 1
    have hden : HasDerivAt (fun l : ℝ => 2 * P.η * P.θ * (1 + l)) (2 * P.η * P.θ) lam := by
      simpa using hlin.const_mul (2 * P.η * P.θ)
    have hdne : 2 * P.η * P.θ * (1 + lam) ≠ 0 := by positivity
    have h := hnum.div hden hdne
    unfold kktEffort
    refine h.congr_deriv ?_
    field_simp
    ring
  · have : 0 < 2 * P.η * P.θ * (1 + lam) ^ 2 := by positivity
    rw [div_neg_iff]; right; exact ⟨by norm_num, this⟩
