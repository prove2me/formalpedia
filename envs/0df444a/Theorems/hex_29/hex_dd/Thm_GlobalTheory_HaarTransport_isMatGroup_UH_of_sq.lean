-- Prove2me | Theorems.hex_29.hex_dd.Thm_GlobalTheory_HaarTransport_isMatGroup_UH_of_sq
-- name    : GlobalTheory.HaarTransport.isMatGroup_UH_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:01.828322+00:00
-- url     : https://prove2.me/theorems/29ddacb3-275f-5e64-a39f-ce8fd35e0dfc
-- title:
--   Haar Transport: is Mat Group UH of sq
-- statement:
--   The Haar Transport construction uses the is Mat Group UH of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnitaryHaarTransportDiagonal.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnitaryHaarTransportDiagonal.lean#L12-L32

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_0b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.HaarTransport

theorem GlobalTheory.HaarTransport.isMatGroup_UH_of_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H * H = 1) : PI.IsMatGroup (UH H) := by sorry
