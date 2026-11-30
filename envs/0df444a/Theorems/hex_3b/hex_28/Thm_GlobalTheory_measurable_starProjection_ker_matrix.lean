-- Prove2me | Theorems.hex_3b.hex_28.Thm_GlobalTheory_measurable_starProjection_ker_matrix
-- name    : GlobalTheory.measurable_starProjection_ker_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:15:55.519057+00:00
-- url     : https://prove2.me/theorems/3b285e1a-702c-5e9d-9307-c340aa48af63
-- title:
--   Global Theory: measurable star Projection ker matrix
-- statement:
--   The Global Theory construction uses the measurable star Projection ker matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableStarProjectionKerMatrix.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableStarProjectionKerMatrix.lean#L115-L120

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_77.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableStarProjectionKerMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.measurable_starProjection_ker_matrix : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (n p : ℕ) (L : X → Matrix (Fin p) (Fin n) ℂ) (v : X → EuclideanSpace ℂ (Fin n)), Continuous L → Continuous v → Measurable fun x => (LinearMap.ker (Matrix.toEuclideanLin (L x))).starProjection (v x) := by sorry
