-- Prove2me | solution 1 for GlobalTheory.T.amplifier_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:34:03.177183+00:00
-- url     : https://prove2.me/submissions/96adb608-2773-43ae-ba3d-a0144c40dde9

import Mathlib
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_d5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypothesesStatement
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : BranchingSupport.Hyps → GlobalTheory.CellAmp.AmpKF := by
  first | exact @GlobalTheory.AmpOrb.ampKF | exact GlobalTheory.AmpOrb.ampKF | (intros; apply GlobalTheory.AmpOrb.ampKF <;> assumption)
end _root_.GlobalTheory.T
