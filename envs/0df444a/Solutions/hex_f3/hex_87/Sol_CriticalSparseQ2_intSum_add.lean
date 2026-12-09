-- Prove2me | solution 1 for CriticalSparseQ2.intSum_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:28:26.413926+00:00
-- url     : https://prove2.me/submissions/43783153-459b-4ff0-9944-af09687c4631

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f g : Nat → Int),
    intSum m (fun k => f k + g k) = intSum m f + intSum m g := by
  intro m f g
  induction m with
  | zero => simp [intSum]
  | succ m ih => simp only [intSum, ih]; ring
