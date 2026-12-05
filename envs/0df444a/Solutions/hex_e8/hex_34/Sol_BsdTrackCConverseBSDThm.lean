-- Prove2me | solution 1 for BsdTrackCConverseBSDThm
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T10:11:58.184966+00:00
-- url     : https://prove2.me/submissions/98cb4e06-3cec-49ac-aafe-738ad51ebb87

import Mathlib

theorem solution {W : Type*} [CommRing W]
    (plus_minus_l_ideal selmer_ideal : Ideal W) (converse_bsd_holds : Prop)
    (hbsd : converse_bsd_holds) (hle : plus_minus_l_ideal ≤ selmer_ideal) :
    converse_bsd_holds ∧ plus_minus_l_ideal ≤ selmer_ideal := by
  exact ⟨hbsd, hle⟩

#print axioms solution
