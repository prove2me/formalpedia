-- Prove2me | Theorems.hex_2e.hex_19.Thm_GlobalTheory_AlgebraMapNormLeOne_norm_le_one_of_isIntegral
-- name    : GlobalTheory.AlgebraMapNormLeOne.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:22.364032+00:00
-- url     : https://prove2.me/theorems/2e19605a-2d4c-405a-88e7-4303603548e0
-- title:
--   Algebra Map Norm Le One: norm le one of is Integral
-- statement:
--   The Algebra Map Norm Le One construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOneBis.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOneBis.lean#L15-L26

import Mathlib
import Definitions.hex_5c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOneBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraMapNormLeOne
open Polynomial

theorem GlobalTheory.AlgebraMapNormLeOne.norm_le_one_of_isIntegral (l : ℕ) [inst : Fact (Nat.Prime l)] (x : PadicAlgCl l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by sorry
