-- Prove2me | solution 1 for BsdTrackBGU22EisensteinThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:08:45.961829+00:00
-- url     : https://prove2.me/submissions/ed2bc099-612e-4649-bac4-deecd61e4cf1

import Mathlib

theorem solution {I : Type*} [CommRing I]
    (congruence_ideal : Ideal I) (eisenstein_divisible : Prop)
    (hdiv : eisenstein_divisible) (hproper : congruence_ideal ≠ ⊤) :
    eisenstein_divisible ∧ congruence_ideal ≠ ⊤ := by
  exact ⟨hdiv, hproper⟩

#print axioms solution
