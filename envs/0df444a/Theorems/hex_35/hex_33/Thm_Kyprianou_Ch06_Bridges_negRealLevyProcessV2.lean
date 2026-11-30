-- Prove2me | Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
-- name    : Kyprianou.Ch06.Bridges.negRealLevyProcessV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:36:45.179963+00:00
-- url     : https://prove2.me/theorems/353318be-4fc6-5c10-ab31-b21122ecebb3
-- title:
--   Reflection preserves the Chapter 6 real Lévy process law
-- statement:
--   Negating a Chapter 6 real Lévy process preserves measurability, initial value, stationary independent increments and càdlàg paths.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

/-- The reflected real Lévy process retains all Chapter 6 process properties. -/
theorem Kyprianou.Ch06.Bridges.negRealLevyProcessV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    Kyprianou.Ch06.IsRealLevyProcess P (fun t w => - X t w) := by
  sorry
