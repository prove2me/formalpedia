-- Prove2me | Theorems.hex_14.hex_7f.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_mv
-- name    : UpperTheory.Esk.ReproducingFormulaLemmas.mv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:19.25651+00:00
-- url     : https://prove2.me/theorems/147f617f-17e9-4881-b51e-7d310cb53adb
-- title:
--   Reproducing Formula Lemmas: mv
-- statement:
--   The Reproducing Formula Lemmas construction uses the mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ExtendMatrixByIdentityAlongIndicesMul.lean#L162-L177

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.ReproducingFormulaLemmas.mv {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : DiffContOnCl ℂ G (Metric.ball 0 r)) :
    ∫ θ in Set.Ioo (-π) π, G (circleMap 0 r θ) = 2 * (π : ℂ) * G 0 := by sorry
