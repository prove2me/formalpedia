-- Prove2me | solution 2 for OV96.phi3_induction_and_m2_square_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:18:56.589987+00:00
-- url     : https://prove2.me/submissions/edb21497-7453-4534-baf5-af0e93ef7dfe

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
open OV96

theorem solution (n r : Int) :
    (n * ((n - 2) * (n - 3) + (n - 1)) - (n - 1) * (n - 1) * (n - 2) = 2) ∧
    ((n - 3) * n + 2 = (n - 1) * (n - 2)) ∧
    (3 * (1 - r + r * r) - (2 - r) * (1 + r) = (2 * r - 1) * (2 * r - 1)) ∧
    (0 ≤ 3 * (1 - r + r * r) - (2 - r) * (1 + r)) := by
  have e : 3 * (1 - r + r * r) - (2 - r) * (1 + r) = (2 * r - 1) * (2 * r - 1) := by ring
  exact ⟨by ring, by ring, e, by rw [e]; exact mul_self_nonneg _⟩
