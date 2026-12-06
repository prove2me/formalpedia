-- Prove2me | Theorems.hex_2b.hex_b2.Thm_Kyprianou_Ch10_Draft_guard_mass_conditionally_complete_lattice
-- name    : Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:47:22.97458+00:00
-- url     : https://prove2.me/theorems/2bb22e1f-b6d7-5ed5-ab00-0f0316bf9acd
-- title:
--   guard mass conditionally complete lattice
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mass_conditionally_complete_lattice :
    ∀ (s : Set Kyprianou.Ch10.Mass), s.Nonempty → BddBelow s → IsGLB s (sInf s) := by
  sorry
