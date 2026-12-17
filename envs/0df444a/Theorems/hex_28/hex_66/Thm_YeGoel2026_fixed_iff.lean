-- Prove2me | Theorems.hex_28.hex_66.Thm_YeGoel2026_fixed_iff
-- name    : YeGoel2026.fixed_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:28:37.528463+00:00
-- url     : https://prove2.me/theorems/28660929-6207-5e8a-860b-90a6f89634f6
-- title:
--   Freezing criterion: the weighted rule fixes a configuration exactly when no two agents at different locations see each other
-- statement:
--   For sorted agents with positive masses, wStep x mu = x if and only if every two agents that see each other are at the same location.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 2, consequences of Lemma 2.2

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem fixed_iff {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k) :
    wStep x μ = x ↔ ∀ i j : Fin n, |x i - x j| ≤ 1 → x i = x j := by
  sorry

end YeGoel2026
