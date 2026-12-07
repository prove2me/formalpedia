-- Prove2me | Theorems.hex_04.hex_86.Thm_Kyprianou_Ch10_Draft_guard_survival_exp_positive
-- name    : Kyprianou.Ch10.Draft.guard_survival_exp_positive
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T09:01:07.860274+00:00
-- url     : https://prove2.me/theorems/0486bfca-b8a6-5e40-8144-79faeb8aaa97
-- title:
--   guard survival exp positive
-- statement:
--   Machine checkable certificate for the Chapter 10 round five wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
set_option autoImplicit false
open scoped NNReal ENNReal
open Filter

theorem Kyprianou.Ch10.Draft.guard_survival_exp_positive :
    ∀ (q x : ℝ), 0 < q → 0 < x →
      Kyprianou.Ch10.Wormhole.R5.killingLaplaceTransform q x < 1 := by
  sorry
