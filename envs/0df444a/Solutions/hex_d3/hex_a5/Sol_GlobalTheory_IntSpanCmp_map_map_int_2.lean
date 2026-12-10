-- Prove2me | solution 2 for GlobalTheory.IntSpanCmp.map_map_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:56:51.043334+00:00
-- url     : https://prove2.me/submissions/0e74945e-056f-4141-a819-8184fa686723

import Mathlib
open MvPolynomial
theorem solution {σ L K : Type} [CommRing L] [CommRing K] (φ : L →+* K) (g : MvPolynomial σ ℤ) :
    map φ (map (Int.castRingHom L) g) = map (Int.castRingHom K) g := by
  rw [map_map]
  congr 1
  exact congrArg _ (RingHom.ext_int _ _)
