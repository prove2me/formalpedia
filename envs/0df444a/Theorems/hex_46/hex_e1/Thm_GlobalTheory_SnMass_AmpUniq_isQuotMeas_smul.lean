-- Prove2me | Theorems.hex_46.hex_e1.Thm_GlobalTheory_SnMass_AmpUniq_isQuotMeas_smul
-- name    : GlobalTheory.SnMass.AmpUniq.isQuotMeas_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:00:08.406828+00:00
-- url     : https://prove2.me/theorems/46e13035-3f25-5399-9da6-c6a179291753
-- title:
--   Amp Uniq: is Quot Meas smul
-- statement:
--   The Amp Uniq construction uses the is Quot Meas smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselAmplitudeIndependentOfQuotientMeasure.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselAmplitudeIndependentOfQuotientMeasure.lean#L15-L20

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_50.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralEqOfQuotientMeasuresBesselUnitaryStatement
import Definitions.hex_71.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodularStatement
import Definitions.hex_4b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.AmpUniq

theorem GlobalTheory.SnMass.AmpUniq.isQuotMeas_smul {k r : ℕ} {μG μR ν : Measure (Mt k r)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : IsQuotMeas μG (c • μR) ν) : IsQuotMeas μG μR (c • ν) := by sorry
