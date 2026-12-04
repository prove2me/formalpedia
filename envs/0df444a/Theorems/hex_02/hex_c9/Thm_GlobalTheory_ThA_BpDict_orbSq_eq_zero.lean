-- Prove2me | Theorems.hex_02.hex_c9.Thm_GlobalTheory_ThA_BpDict_orbSq_eq_zero
-- name    : GlobalTheory.ThA.BpDict.orbSq_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:05:03.840484+00:00
-- url     : https://prove2.me/theorems/02c976c1-9c3c-5b3e-89ca-12f87ff83b3a
-- title:
--   Bp Dict: orb Sq eq zero
-- statement:
--   The Bp Dict construction uses the orb Sq eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardBesselScaleBound.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardBesselScaleBound.lean#L150-L159

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_a9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselEnergyNormalisedFrameChangeStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVectorStatement
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_91.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.BpDict

theorem GlobalTheory.ThA.BpDict.orbSq_eq_zero {k r : ℕ} (L : LocBessel k r) (F : ThB.Mx k r → (L.Wq →L[ℂ] L.Wp)) (γ : Point ℂ (r + 1))
    (hG : ThB.Gpt (Tz k r L.z) (Tz k r L.z') γ < 0) : ThB.orbSq L F γ = 0 := by sorry
