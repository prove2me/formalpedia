-- Prove2me | Theorems.hex_29.hex_d8.Thm_LefebvreLemmas_ineq_hermite_hadamard
-- name    : LefebvreLemmas.ineq_hermite_hadamard
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.99251+00:00
-- url     : https://prove2.me/theorems/29d867c5-f977-5856-b5ad-1ca8b48f6aab
-- title:
--   Hermite hadamard
-- statement:
--   Let $a < b$ and let $f$ be convex and continuous on $[a,b]$. Then
--   $$f\Big(\frac{a+b}{2}\Big)(b-a) \;\le\; \int_a^b f(x)\,dx \;\le\; \frac{f(a)+f(b)}{2}\,(b-a).$$
--   (Hermite–Hadamard inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Hermite-Hadamard inequality: Ch. Hermite, Mathesis 3 (1883), 82; J. Hadamard, J. Math. Pures Appl. 58 (1893), 171-215. Classical.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_hermite_hadamard (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hc : ContinuousOn f (Set.Icc a b)) :
    f ((a + b) / 2) * (b - a) ≤ ∫ x in a..b, f x ∧
      ∫ x in a..b, f x ≤ (f a + f b) / 2 * (b - a) := by sorry

end LefebvreLemmas
