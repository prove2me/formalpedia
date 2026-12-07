-- Prove2me | Theorems.hex_1a.hex_68.Thm_PositivityTheory_BernsteinRamification_Close_soCoinv
-- name    : PositivityTheory.BernsteinRamification.Close.soCoinv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:40:39.029975+00:00
-- url     : https://prove2.me/theorems/1a68f965-81cc-538b-a3d1-b49dae282eb8
-- title:
--   Close: so Coinv
-- statement:
--   The Close construction uses the so Coinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/BernsteinNarrowness/BernsteinClosure/RamifiedMultiplicityOne.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/BernsteinNarrowness/BernsteinClosure/RamifiedMultiplicityOne.lean#L12-L13

import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_02.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_BernsteinClosure_RamifiedMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.BernsteinRamification PositivityTheory.BernsteinRamification.Close

theorem PositivityTheory.BernsteinRamification.Close.soCoinv (hK : GlobalTheory.ThK.KFin) : PositivityTheory.ThKF.SoCoinv := by sorry
