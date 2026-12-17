-- Prove2me | Theorems.hex_2a.hex_e1.Thm_Sublemma_MO_mo_431996
-- name    : Sublemma.MO.mo_431996
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:52.431989+00:00
-- url     : https://prove2.me/theorems/2ae13775-7089-51a2-91e7-c36047721377
-- title:
--   A trace inequality for A + B = I, in the commuting (diagonal) case
-- statement:
--   # A trace inequality for A + B = I, in the commuting (diagonal) case
--   The question asks whether, for positive semidefinite matrices A, B, C with A + B = I
--   and 0 < s < 1, one has Tr[(CAC)^(1+s) B] ≤ Tr[(CBC)^s CAC]; it notes that this is
--   true when A, B, C commute. This file formalizes exactly that commuting case, in its
--   simultaneously diagonalized form: A, B, C are diagonal with nonnegative real entries
--   a i, b i, c i (i : Fin n), a i + b i = 1, and each trace is the sum of the diagonal
--   entries, with real powers taken entrywise (the functional calculus of a diagonal
--   matrix). The noncommutative case asked in the question is NOT formalized.
--
--   Source: https://mathoverflow.net/questions/431996
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/431996

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_431996 : ∀ (n : ℕ) (a b c : Fin n → ℝ) (s : ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) → (∀ i, a i + b i = 1) →
    0 < s → s < 1 →
    ∑ i, (c i * a i * c i) ^ (1 + s) * b i ≤
      ∑ i, (c i * b i * c i) ^ s * (c i * a i * c i) := by sorry
end Sublemma.MO
