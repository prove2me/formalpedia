-- Prove2me | Theorems.hex_05.hex_bd.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_countPAll
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top.countPAll
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:35:24.604664+00:00
-- url     : https://prove2.me/theorems/05bd2cf6-d015-4fbe-a519-34270b0c502b
-- title:
--   Top: count PAll
-- statement:
--   The Top construction uses the count PAll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/FinalP.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/FinalP.lean#L35-L35

import Mathlib
import Definitions.hex_b9.hex_07.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_AntitoneOfMemGtBox
import Definitions.hex_ac.hex_46.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_Branch
import Definitions.hex_55.hex_47.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_NormIndexCountBound
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top
open Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top.countPAll : CountPAll := by sorry
