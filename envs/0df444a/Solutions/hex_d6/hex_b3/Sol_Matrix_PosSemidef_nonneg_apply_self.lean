-- Prove2me | solution 1 for Matrix.PosSemidef.nonneg_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:13:48.817751+00:00
-- url     : https://prove2.me/submissions/51d7feec-ed5c-4e29-a145-536744a0059f

import Mathlib

theorem solution {n R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (hM : M.PosSemidef) (i : n) : 0 ≤ M i i := by
  have hq := hM.2 (Finsupp.single i 1)
  simpa using hq
