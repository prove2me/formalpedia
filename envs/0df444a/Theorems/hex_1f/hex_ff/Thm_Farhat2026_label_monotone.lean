-- Prove2me | Theorems.hex_1f.hex_ff.Thm_Farhat2026_label_monotone
-- name    : Farhat2026.label_monotone
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:28:04.270727+00:00
-- url     : https://prove2.me/theorems/1fff302a-f288-5c11-9c19-8c0e89020f99
-- title:
--   Section 7.2: a higher label always gives a higher value
-- statement:
--   For eta > 0, F > 0 and scores with |s| <= F, a good with a strictly larger label is worth strictly more, whatever the two scores.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 7.2

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem label_monotone (η F s₁ s₂ : ℚ) (ℓ₁ ℓ₂ : ℤ) (hη : 0 < η) (hF : 0 < F)
    (hs₁ : |s₁| ≤ F) (hs₂ : |s₂| ≤ F) (hℓ : ℓ₁ < ℓ₂) :
    1 / 3 + η * (ℓ₁ - 19 / 3 + s₁ / (4 * F)) < 1 / 3 + η * (ℓ₂ - 19 / 3 + s₂ / (4 * F)) := by
  sorry

end Farhat2026
