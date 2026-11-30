-- Prove2me | Theorems.hex_17.hex_1f.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_smul
-- name    : GlobalTheory.SmoothConv.EntrySmoothAt.smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:59:59.709953+00:00
-- url     : https://prove2.me/theorems/171f29cb-db62-54aa-8ca3-cc7fc7583230
-- title:
--   Entry Smooth At: smul
-- statement:
--   The Entry Smooth At construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L67-L68

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
variable {f g : P → Matrix (Fin n) (Fin n) ℂ} {x : P}

theorem GlobalTheory.SmoothConv.EntrySmoothAt.smul (c : ℂ) (hf : EntrySmoothAt f x) :
    EntrySmoothAt (fun y => c • f y) x := by sorry
