-- Prove2me | solution 2 for Gambini2026.exceptional_residues
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:18:59.835833+00:00
-- url     : https://prove2.me/submissions/77aba648-0301-4650-97ef-ccf5e7f6ebb3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
open Gambini2026

theorem solution :
    (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((36 + 29 * a) % 37 = 0 ↔ a = 23)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((33 + 29 * a) % 37 = 0 ↔ a = 18)) := by
  constructor <;> intro a h1 h2 <;> interval_cases a <;> simp


