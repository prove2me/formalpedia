-- Prove2me | Theorems.hex_1a.hex_32.Thm_QEC_Coding_BDL26RandomPerturbation_gridPlaneQuery_cost_le
-- name    : QEC.Coding.BDL26RandomPerturbation.gridPlaneQuery_cost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:59:10.636083+00:00
-- url     : https://prove2.me/theorems/1a324576-9970-4308-ae4f-1cdc1bec408d
-- title:
--   BDL26 Random Perturbation: grid Plane Query cost le
-- statement:
--   The BDL26 Random Perturbation construction uses the grid Plane Query cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/GridEnumerationQuery.lean#L112-L117
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/GridEnumerationQuery.lean#L112-L117

import Definitions.hex_d6.hex_89.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GridPointQuery
import Definitions.hex_90.hex_d1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedTuples
import Definitions.hex_b9.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EventKeyQuery
import Definitions.hex_07.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GridEnumerationQuery
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation

theorem QEC.Coding.BDL26RandomPerturbation.gridPlaneQuery_cost_le {K : ℕ} (L : List (GridCoordinate K)) (a : GridCoordinate K) :
    (gridPlaneQuery L a).2 ≤ 5*L.length^2+L.length := by sorry
