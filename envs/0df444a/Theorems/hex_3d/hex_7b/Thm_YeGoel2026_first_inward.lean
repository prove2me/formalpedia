-- Prove2me | Theorems.hex_3d.hex_7b.Thm_YeGoel2026_first_inward
-- name    : YeGoel2026.first_inward
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:32:09.88685+00:00
-- url     : https://prove2.me/theorems/3d7b87c0-58e8-5bcc-8641-64cbe27530de
-- title:
--   The first agent steps inward whenever it sees an agent at another location
-- statement:
--   For sorted agents with positive masses, if agent 0 sees some agent at a different location, then agent 0 moves strictly to the right.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 2, consequences of Lemma 2.2

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem first_inward {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (i₀ : Fin n) (h₀ : (i₀ : ℕ) = 0) (hsee : ∃ k : Fin n, |x i₀ - x k| ≤ 1 ∧ x i₀ ≠ x k) :
    x i₀ < wStep x μ i₀ := by
  sorry

end YeGoel2026
