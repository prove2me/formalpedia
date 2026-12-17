-- Prove2me | Theorems.hex_13.hex_5f.Thm_Sublemma_MO_mo_193485
-- name    : Sublemma.MO.mo_193485
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:17.244453+00:00
-- url     : https://prove2.me/theorems/135fdf9f-6729-5280-951d-6317181e1e0c
-- title:
--   Covering the one-dimensional hypercube
-- statement:
--   # Covering the one-dimensional hypercube
--   The question asks for the number of radius-r balls needed to cover hypercube
--   vertices. In dimension one, for 0 < r < 1/2, no single open ball covers both
--   vertices 0 and 1, while two balls suffice.
--
--   Source: https://mathoverflow.net/questions/193485
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/193485

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_193485 : (∀ c r : ℝ, r < 1/2 → ¬ (|0-c| < r ∧ |1-c| < r)) ∧
    (∀ r : ℝ, 0 < r → ∃ c₀ c₁ : ℝ, |0-c₀| < r ∧ |1-c₁| < r) := by sorry
end Sublemma.MO
