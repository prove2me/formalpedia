-- Prove2me | solution 1 for BsdTrackCGU31DivisibilityBoundThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:17:10.017497+00:00
-- url     : https://prove2.me/submissions/9486cbde-c4ba-4f8a-a861-b14972e8bfc7

import Mathlib

theorem solution {W : Type*} [CommRing W]
    (p_adic_l_ideal selmer_char_ideal : Ideal W) (non_ordinary_div_holds : Prop)
    (hdiv : non_ordinary_div_holds) (hle : p_adic_l_ideal ≤ selmer_char_ideal) :
    non_ordinary_div_holds ∧ p_adic_l_ideal ≤ selmer_char_ideal := by
  exact ⟨hdiv, hle⟩

#print axioms solution
