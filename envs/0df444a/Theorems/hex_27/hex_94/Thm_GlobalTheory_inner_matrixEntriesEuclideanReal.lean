-- Prove2me | Theorems.hex_27.hex_94.Thm_GlobalTheory_inner_matrixEntriesEuclideanReal
-- name    : GlobalTheory.inner_matrixEntriesEuclideanReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:34:51.765818+00:00
-- url     : https://prove2.me/theorems/27942656-868c-59df-94e4-14079dad7e93
-- title:
--   Global Theory: inner matrix Entries Euclidean Real
-- statement:
--   The Global Theory construction uses the inner matrix Entries Euclidean Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasisReTraceMulConjTranspose.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasisReTraceMulConjTranspose.lean#L17-L26

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_43.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory

theorem GlobalTheory.inner_matrixEntriesEuclideanReal (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    inner ℝ (matrixEntriesEuclideanReal n Y) (matrixEntriesEuclideanReal n X)
      = ((X * Yᴴ).trace).re := by sorry
