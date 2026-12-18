-- Prove2me | Theorems.hex_45.hex_4b.Thm_ProperEqExtensive_PPADRed_rat_approx_unique
-- name    : ProperEqExtensive.PPADRed.rat_approx_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:06:19.415568+00:00
-- url     : https://prove2.me/theorems/454b27c2-3c73-57f8-9b2b-f12e07464351
-- title:
--   Uniqueness of rational reconstruction
-- statement:
--   Let $H \ge 1$ and let $r$ be a real number. Suppose $a, b \in \mathbb{Q}$ are written in lowest terms with denominators at most $H$, and both are close to $r$:
--
--   $$|a - r| < \frac{1}{2H^2}, \qquad |b - r| < \frac{1}{2H^2}.$$
--
--   Then $a = b$.
--
--   This is the uniqueness half of rational reconstruction. A sufficiently good approximation of a real number determines at most one fraction with bounded denominator. That is why an exact rational point, whose denominator is known to be bounded, can be recovered by rounding a nearby approximation.
--
--   **Formalization Note** The denominators are Mathlib's reduced denominators `Rat.den`; when $H = 0$ the hypotheses are vacuous.
-- source:
--   Standard rational reconstruction fact (cf. Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization, Sec. 5.1). Used for arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 (2): recovering the exact limit point after Lemma 5.3/5.5.

import Mathlib

namespace ProperEqExtensive.PPADRed

theorem rat_approx_unique (a b : ℚ) (H : ℕ) (ha : a.den ≤ H) (hb : b.den ≤ H) (r : ℝ) (hra : |(a : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) (hrb : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) : a = b := by sorry

end ProperEqExtensive.PPADRed
