-- Prove2me | Theorems.hex_1f.hex_e2.Thm_GlobalTheory_AmpOrbGap_ampKF
-- name    : GlobalTheory.AmpOrbGap.ampKF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:33.342326+00:00
-- url     : https://prove2.me/theorems/1fe24755-2ba0-5ad9-a232-24b226cf747e
-- title:
--   Amp Orb Gap: amp KF
-- statement:
--   The Amp Orb Gap construction uses the amp KF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqKFiniteOrbitalIntegralGap.lean#L17-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqKFiniteOrbitalIntegralGap.lean#L17-L114

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_26.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGap
import Theorems.hex_14.hex_4c.Thm_GlobalTheory_AmpOrb_ampKF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrbGap
open GlobalTheory.AmpOrb GlobalTheory.CellOrbInt

theorem GlobalTheory.AmpOrbGap.ampKF : GlobalTheory.GapIn.Hyp → GlobalTheory.GapIn.AmpKF0 := by sorry
