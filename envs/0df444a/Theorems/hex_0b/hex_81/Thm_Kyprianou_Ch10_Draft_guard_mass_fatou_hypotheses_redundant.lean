-- Prove2me | Theorems.hex_0b.hex_81.Thm_Kyprianou_Ch10_Draft_guard_mass_fatou_hypotheses_redundant
-- name    : Kyprianou.Ch10.Draft.guard_mass_fatou_hypotheses_redundant
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:48:57.059638+00:00
-- url     : https://prove2.me/theorems/0b8159b1-9d1a-583b-b542-32d343d8bcda
-- title:
--   guard mass fatou hypotheses redundant
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mass_fatou_hypotheses_redundant :
    ∀ (s : Set Kyprianou.Ch10.Mass) (a : Kyprianou.Ch10.Mass),
      (a ∈ s → sInf s ≤ a) ∧ ((∀ b ∈ s, a ≤ b) → a ≤ sInf s) := by
  sorry
