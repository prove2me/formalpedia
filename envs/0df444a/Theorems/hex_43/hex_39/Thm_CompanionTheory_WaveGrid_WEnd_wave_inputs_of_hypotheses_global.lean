-- Prove2me | Theorems.hex_43.hex_39.Thm_CompanionTheory_WaveGrid_WEnd_wave_inputs_of_hypotheses_global
-- name    : CompanionTheory.WaveGrid.WEnd.wave_inputs_of_hypotheses_global
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:21:47.863734+00:00
-- url     : https://prove2.me/theorems/4339e891-fad2-55e4-91a0-209853341ecb
-- title:
--   WEnd: wave inputs of hypotheses global
-- statement:
--   The WEnd construction uses the wave inputs of hypotheses global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveInputsOfHypothesesGlobal.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveInputsOfHypothesesGlobal.lean#L37-L58

import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_d6.hex_70.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveInputsOfHypothesesGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WEnd
open Formalism.FourierDecayAlt BranchingSupport

theorem CompanionTheory.WaveGrid.WEnd.wave_inputs_of_hypotheses_global (H : HypsG) : In91 := by sorry
