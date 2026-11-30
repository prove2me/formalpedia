-- Prove2me | Theorems.hex_08.hex_cd.Thm_GlobalTheory_PhiEigenfun_vec_comm
-- name    : GlobalTheory.PhiEigenfun.vec_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:10.073144+00:00
-- url     : https://prove2.me/theorems/08cd90e9-be2f-56c3-b2bd-242dbd0d884e
-- title:
--   Phi Eigenfun: vec comm
-- statement:
--   The Phi Eigenfun construction uses the vec comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L196-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L196-L205

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [FiniteDimensional ℂ E]

theorem GlobalTheory.PhiEigenfun.vec_comm {U : Set E} (hU : IsOpen U) (S T : E →ₗ[ℂ] E) :
    vec hU S * vec hU T - vec hU T * vec hU S = vec hU (T ∘ₗ S) - vec hU (S ∘ₗ T) := by sorry
