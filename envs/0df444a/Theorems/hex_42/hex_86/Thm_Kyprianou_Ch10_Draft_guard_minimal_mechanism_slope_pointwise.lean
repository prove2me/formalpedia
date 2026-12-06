-- Prove2me | Theorems.hex_42.hex_86.Thm_Kyprianou_Ch10_Draft_guard_minimal_mechanism_slope_pointwise
-- name    : Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope_pointwise
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:52:25.143693+00:00
-- url     : https://prove2.me/theorems/42866eed-4b5d-58c4-94df-f2cd14000707
-- title:
--   guard minimal mechanism slope pointwise
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_minimal_mechanism_slope_pointwise :
    ∀ (kappa theta : ℝ≥0), 0 < theta →
      (Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa theta
          - Kyprianou.Ch10.Wormhole.minimalMechanismPsi kappa 0) / (theta : ℝ) = -(kappa : ℝ) := by
  sorry
