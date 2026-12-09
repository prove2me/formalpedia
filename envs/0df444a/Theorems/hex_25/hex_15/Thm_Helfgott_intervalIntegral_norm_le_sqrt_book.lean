-- Prove2me | Theorems.hex_25.hex_15.Thm_Helfgott_intervalIntegral_norm_le_sqrt_book
-- name    : Helfgott.intervalIntegral_norm_le_sqrt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:12:22.884978+00:00
-- url     : https://prove2.me/theorems/25150c86-fa2c-5650-9a9d-1a3c18256b22
-- title:
--   Cauchy-Schwarz on an interval via AM-GM
-- statement:
--   Let $g:\mathbb R\to\mathbb C$ be continuous with $\int|g|^2\le A$, where $A>0$, and let $a<b$. Then $\int_a^b|g|\le\sqrt{A\,(b-a)}$.
-- source:
--   TernaryGoldbach.Explicit.LineZeros.intervalIntegral_norm_le_sqrt

import Mathlib
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem intervalIntegral_norm_le_sqrt_book {g : ℝ → ℂ} (hg : Continuous g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) {A : ℝ} (hA : 0 < A) (hgA : ∫ t, ‖g t‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ‖g t‖ ≤ √(A * (b - a)) := by sorry

end Helfgott
