-- Prove2me | Theorems.hex_25.hex_66.Thm_Kyprianou_Ch06_Bridges_tailResidualTopIffV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualTopIffV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:04:43.635345+00:00
-- url     : https://prove2.me/theorems/2566fb7b-2217-51fb-b73a-f573ec0f73ba
-- title:
--   Tail residual is infinite iff life is infinite
-- statement:
--   The stopped tail residual lifetime is infinite exactly when total local time is infinite; finite life gives a finite coercion residual.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; infinite-life case split for stopped tail, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailResidualTopIffV2 {Omega : Type} [MeasurableSpace Omega] (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega) : ((if life w = ⊤ then (⊤ : WithTop NNReal) else ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal)) = ⊤) ↔ life w = ⊤ := by sorry
