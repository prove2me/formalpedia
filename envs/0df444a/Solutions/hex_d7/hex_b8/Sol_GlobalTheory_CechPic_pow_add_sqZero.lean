-- Prove2me | solution 1 for GlobalTheory.CechPic.pow_add_sqZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:20:31.053948+00:00
-- url     : https://prove2.me/submissions/6da10034-36f9-4537-b9af-8a3dee799a9d

import Mathlib

theorem solution {A : Type*} [CommRing A] (v M : A) (hM : M * M = 0) (k : ℕ) :
    (v + M) ^ (k + 1) = v ^ (k + 1) + (k + 1) * M * v ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h : (v + M) ^ (n + 1 + 1) = (v + M) * (v + M) ^ (n + 1) := by ring
    rw [h, ih]
    push_cast
    linear_combination ((n:A) + 1) * v ^ n * hM
