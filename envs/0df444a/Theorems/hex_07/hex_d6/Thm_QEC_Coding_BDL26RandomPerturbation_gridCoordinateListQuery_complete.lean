-- Prove2me | Theorems.hex_07.hex_d6.Thm_QEC_Coding_BDL26RandomPerturbation_gridCoordinateListQuery_complete
-- name    : QEC.Coding.BDL26RandomPerturbation.gridCoordinateListQuery_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:58:28.413838+00:00
-- url     : https://prove2.me/theorems/07d657b3-8e1d-4259-a02b-b43a8fb17591
-- title:
--   BDL26 Random Perturbation: grid Coordinate List Query complete
-- statement:
--   The BDL26 Random Perturbation construction uses the grid Coordinate List Query complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/GridEnumerationQuery.lean#L51-L60
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/GridEnumerationQuery.lean#L51-L60

import Definitions.hex_d6.hex_89.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GridPointQuery
import Definitions.hex_90.hex_d1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedTuples
import Definitions.hex_b9.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_EventKeyQuery
import Definitions.hex_07.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_GridEnumerationQuery
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation

theorem QEC.Coding.BDL26RandomPerturbation.gridCoordinateListQuery_complete (K : ℕ) (g : GridCoordinate K) :
    g ∈ (gridCoordinateListQuery K).1 := by sorry
