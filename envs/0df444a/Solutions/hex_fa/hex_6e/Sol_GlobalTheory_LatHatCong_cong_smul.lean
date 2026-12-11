-- Prove2me | solution 1 for GlobalTheory.LatHatCong.cong_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:56:57.561261+00:00
-- url     : https://prove2.me/submissions/b37033ca-aaaa-41bc-b2a6-1aae46e89f98

import Mathlib
open scoped Matrix
open NumberField

theorem solution {R : Type} [CommRing R] {n : ℕ} {K : Matrix (Fin n) (Fin n) R} {t c : R} {M : ℕ} {u y : Fin n → R}
    (e : t • (K *ᵥ u - u) = M • y) : t • (K *ᵥ (c • u) - c • u) = M • (c • y) := by
  have : K *ᵥ (c • u) - c • u = c • (K *ᵥ u - u) := by
    rw [Matrix.mulVec_smul, smul_sub]
  rw [this, smul_comm t c, e, smul_comm c]
