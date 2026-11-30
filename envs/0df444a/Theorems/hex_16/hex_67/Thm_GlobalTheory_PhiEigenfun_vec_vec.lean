-- Prove2me | Theorems.hex_16.hex_67.Thm_GlobalTheory_PhiEigenfun_vec_vec
-- name    : GlobalTheory.PhiEigenfun.vec_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:12.964425+00:00
-- url     : https://prove2.me/theorems/1667bd4d-49ef-5e90-96d0-a395f4752420
-- title:
--   Phi Eigenfun: vec vec
-- statement:
--   The Phi Eigenfun construction uses the vec vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L180-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean#L180-L194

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

theorem GlobalTheory.PhiEigenfun.vec_vec {U : Set E} (hU : IsOpen U) (S T : E →ₗ[ℂ] E) (F : holSpace U) {z : E} (hz : z ∈ U) :
    (vec hU S (vec hU T F)).1 z =
      fderiv ℂ (fderiv ℂ F.1) z (S z) (T z) + fderiv ℂ F.1 z (T (S z)) := by sorry
