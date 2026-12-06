-- Prove2me | solution 1 for PvsNP.ClippedCRTBucketExtrema.periodic_clip_hit_from_attained_extrema
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:57:31.872671+00:00
-- url     : https://prove2.me/submissions/13c708ce-6bfa-492f-960c-0e096920b69c

import Mathlib

set_option autoImplicit false

theorem solution
    (values : Set ℤ) (lo hi start period width : ℤ)
    (attainsLo : lo ∈ values) (attainsHi : hi ∈ values)
    (below : ∀ z ∈ values, lo ≤ z) (above : ∀ z ∈ values, z ≤ hi)
    (diameter : hi - lo ≤ width) :
    (∃ z ∈ values, ∃ j : ℤ, start+j*period ≤ z ∧ z < start+j*period+width) ↔
      (∃ j : ℤ, start+j*period ≤ lo ∧ lo < start+j*period+width) ∨
        (∃ j : ℤ, start+j*period ≤ hi ∧ hi < start+j*period+width) := by
  constructor
  · rintro ⟨z, member, copy, left, right⟩
    by_cases before : lo < start + copy * period
    · right
      refine ⟨copy, left.trans (above z member), ?_⟩
      omega
    · left
      exact ⟨copy, le_of_not_gt before, (below z member).trans_lt right⟩
  · rintro (h | h)
    · exact ⟨lo, attainsLo, h⟩
    · exact ⟨hi, attainsHi, h⟩
