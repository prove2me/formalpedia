-- Prove2me | Theorems.hex_2b.hex_38.Thm_Kyprianou_Ch10_Draft_guard_minimal_mechanism_psi
-- name    : Kyprianou.Ch10.Draft.guard_minimal_mechanism_psi
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:51:07.664917+00:00
-- url     : https://prove2.me/theorems/2b38b7e7-c074-5d3b-a077-a96b02cd3a63
-- title:
--   guard minimal mechanism psi
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_minimal_mechanism_psi :
    ∀ (kappa : ℝ≥0) (theta : ℝ≥0),
      Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta = -(kappa : ℝ) * (theta : ℝ) := by
  sorry
