-- Prove2me | Theorems.hex_27.hex_20.Thm_GlobalTheory_OnbSum_sum_norm_sq_of_isometry
-- name    : GlobalTheory.OnbSum.sum_norm_sq_of_isometry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:06:40.343412+00:00
-- url     : https://prove2.me/theorems/27204378-245b-5814-9c84-80db7c1380e2
-- title:
--   Onb Sum: sum norm sq of isometry
-- statement:
--   The Onb Sum construction uses the sum norm sq of isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L32-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L32-L56

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqOfIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Matrix
open GlobalTheory GlobalTheory.OnbSum

theorem GlobalTheory.OnbSum.sum_norm_sq_of_isometry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : Matrix ι κ ℂ) (hM : Mᴴ * M = 1)
    (y : κ → V) : ∑ i, ‖∑ p, M i p • y p‖ ^ 2 = ∑ p, ‖y p‖ ^ 2 := by sorry
