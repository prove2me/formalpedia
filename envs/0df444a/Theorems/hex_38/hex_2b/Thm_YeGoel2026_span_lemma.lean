-- Prove2me | Theorems.hex_38.hex_2b.Thm_YeGoel2026_span_lemma
-- name    : YeGoel2026.span_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:48:53.486256+00:00
-- url     : https://prove2.me/theorems/382b7dd2-c1cc-5a38-a7e3-30de64226923
-- title:
--   Lemma 2.4 (span): an unsettled cell has F_c + F_{c+1} = 2q dist(c, c+2)
-- statement:
--   In a chain, for a cell c, c+1, c+2 with masses 1, 2q, 1 whose middle agent sees both others, F_c + F_{c+1} = 2q (x_{c+2} - x_c).
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Lemma 2.4

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem span_lemma {n : ℕ} (x μ : Fin n → ℝ) (q : ℝ) (hx : Monotone x)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → 1 < |x a - x b|)
    (c c₁ c₂ : Fin n) (h₁ : (c₁ : ℕ) = c + 1) (h₂ : (c₂ : ℕ) = c + 2)
    (hm0 : μ c = 1) (hm1 : μ c₁ = 2 * q) (hm2 : μ c₂ = 1)
    (hs1 : |x c - x c₁| ≤ 1) (hs2 : |x c₁ - x c₂| ≤ 1) :
    cutTension x μ ((c : ℕ) + 1) + cutTension x μ ((c : ℕ) + 2) = 2 * q * (x c₂ - x c) := by
  sorry

end YeGoel2026
