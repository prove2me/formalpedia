-- Prove2me | Theorems.hex_39.hex_cf.Thm_Sublemma_MO_mo_135078
-- name    : Sublemma.MO.mo_135078
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:08.3744+00:00
-- url     : https://prove2.me/theorems/39cf098b-bbdd-5758-8433-81832021627f
-- title:
--   The one-variable circular-difference integral
-- statement:
--   # The one-variable circular-difference integral
--
--   When N = 1 in the question, the circular difference is |t₁-t₁| = 0.
--   The remaining exponential integral has the closed form below, including
--   the separate a = 0 case. The formula is proved for complex a and real T.
--
--   Source: https://mathoverflow.net/questions/135078
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/135078

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_135078 : (∀ a : ℂ, a ≠ 0 → ∀ T : ℝ,
    (∫ t : ℝ in 0..T, Complex.exp (a * t)) = (Complex.exp (a * T) - 1) / a) ∧
    (∀ T : ℝ, (∫ _t : ℝ in 0..T, (1 : ℂ)) = T) := by sorry
end Sublemma.MO
