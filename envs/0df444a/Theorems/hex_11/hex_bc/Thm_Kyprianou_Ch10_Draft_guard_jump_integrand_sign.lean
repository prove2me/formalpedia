-- Prove2me | Theorems.hex_11.hex_bc.Thm_Kyprianou_Ch10_Draft_guard_jump_integrand_sign
-- name    : Kyprianou.Ch10.Draft.guard_jump_integrand_sign
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T05:55:21.127073+00:00
-- url     : https://prove2.me/theorems/11bcbb3b-12da-5c1c-9e36-32c4823026eb
-- title:
--   guard jump integrand sign
-- statement:
--   Machine checkable certificate for the Chapter 10 round three audit. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 3 source fidelity and over-constraint audit

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_jump_integrand_sign :
    ∀ (theta z : Kyprianou.Ch10.Time),
      (z < 1 → 0 ≤ Kyprianou.Ch10.Mechanism.jumpIntegrand theta z) ∧
      (1 ≤ z → Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ≤ 0) := by
  sorry
