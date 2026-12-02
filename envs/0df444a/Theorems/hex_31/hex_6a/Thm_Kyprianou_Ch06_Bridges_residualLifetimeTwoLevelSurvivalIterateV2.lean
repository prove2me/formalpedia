-- Prove2me | Theorems.hex_31.hex_6a.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTwoLevelSurvivalIterateV2
-- name    : Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:02:19.253193+00:00
-- url     : https://prove2.me/theorems/316af320-9d98-5e0c-a257-7a86f673c846
-- title:
--   Two-level survival implies first-level survival with monotone residuals
-- statement:
--   If the combined local-time level s+t survives (finite lifetime strictly above s+t), then s already survives, the residual after s+t is monotone below the residual after s, and it unfolds to successive residuals. Packages two-level survival iteration for Theorem 6.15 part 1 strict-tail regeneration.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small WithTop NNReal iteration step combining tailResidualMonoV2 and tailResidualAddV2 with telescoping. The strong-Markov factorisation remains in the parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
    (life : WithTop NNReal) (s t : NNReal) (h : life ≠ ⊤)
    (hst : ((s + t : NNReal) : WithTop NNReal) < life) :
    ((s : WithTop NNReal) < life) ∧
      (((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) ≤
        ((life.untopD 0 - s : NNReal) : WithTop NNReal)) ∧
      (((life.untopD 0 - (s + t) : NNReal) : WithTop NNReal) =
        ((life.untopD 0 - s - t : NNReal) : WithTop NNReal)) := by sorry
