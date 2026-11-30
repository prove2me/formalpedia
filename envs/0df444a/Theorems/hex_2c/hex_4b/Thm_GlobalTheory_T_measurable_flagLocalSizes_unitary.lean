-- Prove2me | Theorems.hex_2c.hex_4b.Thm_GlobalTheory_T_measurable_flagLocalSizes_unitary
-- name    : GlobalTheory.T.measurable_flagLocalSizes_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:42:55.602235+00:00
-- url     : https://prove2.me/theorems/2c4be6ac-c72b-5ce4-accc-fb0ee96e6f90
-- title:
--   T: measurable flag Local Sizes unitary
-- statement:
--   The T construction uses the measurable flag Local Sizes unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagLocalSizesUnitaryStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableFlagLocalSizesUnitaryStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_58.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.measurable_flagLocalSizes_unitary : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) (i : Fin a), Measurable fun g : Formalism.REAL.UJ ε => locSize j W (uMat g) i := by sorry
