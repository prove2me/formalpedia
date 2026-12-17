-- Prove2me | Theorems.hex_22.hex_ac.Thm_YeGoel2026_average_lemma
-- name    : YeGoel2026.average_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:24:46.684461+00:00
-- url     : https://prove2.me/theorems/22acc1ff-5c88-5733-a0f9-30f51e4130c9
-- title:
--   Lemma 5.1 (average): a cut crossed by one edge gets a weighted average of the three nearby tensions
-- statement:
--   If the edge between i and i+1 is the only edge across their cut before and after a round, the new tension is alpha F_{i-1} + (1 - alpha - beta) F_i + beta F_{i+1} with alpha = mu_{i+1}/sigma_i and beta = mu_i/sigma_{i+1}, and alpha, beta >= 0 with alpha + beta <= 1.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Lemma 5.1

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem average_lemma {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (i i₁ : Fin n) (hi : (i₁ : ℕ) = i + 1)
    (hcut : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b → |x a - x b| ≤ 1 → a = i ∧ b = i₁)
    (hcut' : ∀ a b : Fin n, (a : ℕ) < i + 1 → (i : ℕ) + 1 ≤ b →
      |wStep x μ a - wStep x μ b| ≤ 1 → a = i ∧ b = i₁)
    (hsee : |x i - x i₁| ≤ 1) (hsee' : |wStep x μ i - wStep x μ i₁| ≤ 1) :
    cutTension (wStep x μ) μ ((i : ℕ) + 1) =
        μ i₁ / seenMass x μ i * cutTension x μ i
        + (1 - μ i₁ / seenMass x μ i - μ i / seenMass x μ i₁) * cutTension x μ ((i : ℕ) + 1)
        + μ i / seenMass x μ i₁ * cutTension x μ ((i : ℕ) + 2) ∧
      0 ≤ μ i₁ / seenMass x μ i ∧ 0 ≤ μ i / seenMass x μ i₁ ∧
      μ i₁ / seenMass x μ i + μ i / seenMass x μ i₁ ≤ 1 := by
  sorry

end YeGoel2026
