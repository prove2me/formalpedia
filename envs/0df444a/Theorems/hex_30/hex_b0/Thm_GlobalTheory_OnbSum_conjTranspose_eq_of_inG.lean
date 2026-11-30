-- Prove2me | Theorems.hex_30.hex_b0.Thm_GlobalTheory_OnbSum_conjTranspose_eq_of_inG
-- name    : GlobalTheory.OnbSum.conjTranspose_eq_of_inG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:06:46.54244+00:00
-- url     : https://prove2.me/theorems/30b0e47e-0a84-5ca8-89c0-09e5f9ab90ec
-- title:
--   Onb Sum: conj Transpose eq of in G
-- statement:
--   The Onb Sum construction uses the conj Transpose eq of in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L8-L14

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

theorem GlobalTheory.OnbSum.conjTranspose_eq_of_inG {n : ℕ} {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ}
    (h : inG ε X) : Xᴴ = -(Jm ε * X * Jm ε) := by sorry
