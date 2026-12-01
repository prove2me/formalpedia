-- Prove2me | Theorems.hex_38.hex_27.Thm_Kyprianou_Ch06_Bridges_survivalUntopDResidualIffV2
-- name    : Kyprianou.Ch06.Bridges.survivalUntopDResidualIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:00:43.704637+00:00
-- url     : https://prove2.me/theorems/38272214-7e9b-5569-b171-7238c176559b
-- title:
--   Survival is equivalent to residual positivity on finite life
-- statement:
--   On finite total local time, survival past s is equivalent to the residual untopD lifetime exceeding s.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; residual lifetime characterisation for stopped tail, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.survivalUntopDResidualIffV2 {Omega : Type} [MeasurableSpace Omega] (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega) (hfin : life w ≠ ⊤) : ((s : WithTop NNReal) < life w) ↔ s < (life w).untopD 0 := by sorry
