-- Prove2me | solution 1 for Sublemma.MO.mo_458321
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:12.855864+00:00
-- url     : https://prove2.me/submissions/d214ea85-2f98-4273-807f-a57d8b92be95

import Mathlib

set_option autoImplicit false

theorem solution : ∀ x lo hi : ℝ, lo ≤ x → x ≤ hi →
    ((1 + ((lo+hi)/2-1) ≤ x) →
      (lo+hi)/2 ≤ x ∧ x ≤ hi ∧ hi-(lo+hi)/2 = (hi-lo)/2) ∧
    (¬ (1 + ((lo+hi)/2-1) ≤ x) →
      lo ≤ x ∧ x ≤ (lo+hi)/2 ∧ (lo+hi)/2-lo = (hi-lo)/2) := by
  intro x lo hi h1 h2
  constructor
  · intro h; refine ⟨by linarith, h2, by ring⟩
  · intro h; refine ⟨h1, by linarith, by ring⟩
