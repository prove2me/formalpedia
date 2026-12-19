-- Prove2me | Theorems.hex_03.hex_99.Thm_mo_160467
-- name    : mo_160467
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:20:15.490377+00:00
-- url     : https://prove2.me/theorems/03997011-c60a-5b58-a9fa-6950b044c3f8
-- title:
--   mo:160467
-- statement:
--   Lean 4.33.1 formalization of mo:160467.
-- source:
--   mo-160467

import Mathlib

theorem mo_160467 : ∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) := by sorry
