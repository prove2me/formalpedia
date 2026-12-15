-- Prove2me | Theorems.hex_28.hex_7f.Thm_ZariskiCancellation_zariski_cancellation_A2
-- name    : ZariskiCancellation.zariski_cancellation_A2
-- status  : Open
-- author  : @LG
-- created : 2026-12-15T17:35:16.899578+00:00
-- url     : https://prove2.me/theorems/287f3f8f-85fe-5b32-a00a-022d3f04891a
-- title:
--   Proved case — cancellation for A² (Fujita, Miyanishi-Sugie)
-- statement:
--   Cancellation for the affine plane: if A[T] ≅ C[x1,x2,x3] then A ≅ C[x1,x2]. Proved by Fujita and Miyanishi-Sugie (1979-80) in characteristic 0.
-- source:
--   https://lefttosolve.com/p/zariski-cancellation-affine-three-space ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/zariski-cancellation-affine-three-space.lean

import Mathlib

namespace ZariskiCancellation
theorem zariski_cancellation_A2 :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) := by sorry
end ZariskiCancellation
