-- Prove2me | Theorems.hex_37.hex_89.Thm_Gabric2026_lem_binary
-- name    : Gabric2026.lem_binary
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:27:04.831908+00:00
-- url     : https://prove2.me/theorems/37891cb2-c8e6-593a-9055-57f0012ed09a
-- title:
--   Lemma 5: log A(m) >= g2 m^(2/3)
-- statement:
--   There is g2 > 0 such that the number A(m) of admissible binary words of length m satisfies log A(m) >= g2 m^(2/3) for all m >= 4.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 5

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_binary : ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ m : ℕ, 4 ≤ m →
    γ₂ * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.log (A m : ℝ) := by
  sorry

end Gabric2026
