-- Prove2me | Theorems.hex_07.hex_0d.Thm_Sublemma_MO_mo_210278
-- name    : Sublemma.MO.mo_210278
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:34.53167+00:00
-- url     : https://prove2.me/theorems/070d4a79-cc35-51c9-8696-3c448c8b97e9
-- title:
--   Integral points in a bounded box on the specified curve
-- statement:
--   # Integral points in a bounded box on the specified curve
--   The question concerns rational points on 2y² = x⁶ - x² + 2. Among integer
--   points with -3 ≤ x ≤ 3 and -19 ≤ y ≤ 19, exactly ten satisfy the equation.
--   Fin 7 and Fin 39 encode these intervals by subtracting 3 and 19 respectively.
--
--   Source: https://mathoverflow.net/questions/210278
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/210278

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_210278 : (Finset.univ.filter fun p : Fin 7 × Fin 39 =>
    2*((p.2.val : ℤ)-19)^2 = ((p.1.val : ℤ)-3)^6 - ((p.1.val : ℤ)-3)^2 + 2).card = 10 := by sorry
end Sublemma.MO
