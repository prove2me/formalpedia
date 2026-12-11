-- Prove2me | solution 1 for GlobalTheory.LatHatCong.cong_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:10:35.765588+00:00
-- url     : https://prove2.me/submissions/b9b4db5d-d6f8-4b5b-9575-44c794d455a0

import Mathlib
open scoped Matrix

theorem solution {R : Type} [CommRing R] {n : ℕ} {K : Matrix (Fin n) (Fin n) R} {t : R} {M : ℕ} {u w y y' : Fin n → R}
    (e : t • (K *ᵥ u - u) = M • y) (e' : t • (K *ᵥ w - w) = M • y') :
    t • (K *ᵥ (u + w) - (u + w)) = M • (y + y') := by
  have : K *ᵥ (u + w) - (u + w) = (K *ᵥ u - u) + (K *ᵥ w - w) := by
    rw [Matrix.mulVec_add]; abel
  rw [this, smul_add, e, e', smul_add]
