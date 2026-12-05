-- Prove2me | solution 1 for BsdTrackCKlingenEisensteinThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:15:09.946803+00:00
-- url     : https://prove2.me/submissions/cd812b1a-9183-4941-9acb-be8599139188

import Mathlib

theorem solution
    (constant_term_vanishes klingen_lift_exists : Prop) (congruence_modulus : ℕ)
    (hlift : constant_term_vanishes → klingen_lift_exists)
    (hmod : 0 < congruence_modulus) :
    constant_term_vanishes → klingen_lift_exists ∧ 0 < congruence_modulus := by
  intro h
  exact ⟨hlift h, hmod⟩

#print axioms solution
