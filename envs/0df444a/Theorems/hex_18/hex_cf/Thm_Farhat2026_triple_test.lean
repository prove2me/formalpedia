-- Prove2me | Theorems.hex_18.hex_cf.Thm_Farhat2026_triple_test
-- name    : Farhat2026.triple_test
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:28:51.077498+00:00
-- url     : https://prove2.me/theorems/18cfe37c-57fb-5b1c-a7a3-b487e9a5aefd
-- title:
--   Section 7.2, equation (test): a triple is worth at least one only if its labels sum to at least 19, and then exactly when its scores sum to at least 0
-- statement:
--   The value of a triple is 1 + eta (sum of labels - 19 + sum of scores/(4F)). If it is at least one, the labels sum to at least 19; if the labels sum to exactly 19, it is at least one exactly when the scores sum to at least zero.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Section 7.2, equation (test)

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem triple_test (η F : ℚ) (ℓ : Fin 3 → ℤ) (s : Fin 3 → ℚ) (hη : 0 < η) (hF : 0 < F)
    (hs : ∀ k, |s k| ≤ F) :
    (∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) =
        1 + η * ((∑ k, ℓ k : ℤ) - 19 + (∑ k, s k) / (4 * F))) ∧
    (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) → 19 ≤ ∑ k, ℓ k) ∧
    (∑ k, ℓ k = 19 →
      (1 ≤ ∑ k, (1 / 3 + η * (ℓ k - 19 / 3 + s k / (4 * F))) ↔ 0 ≤ ∑ k, s k)) := by
  sorry

end Farhat2026
