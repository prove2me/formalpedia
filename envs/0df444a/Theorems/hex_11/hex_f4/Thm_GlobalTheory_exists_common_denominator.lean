-- Prove2me | Theorems.hex_11.hex_f4.Thm_GlobalTheory_exists_common_denominator
-- name    : GlobalTheory.exists_common_denominator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:45:54.617907+00:00
-- url     : https://prove2.me/theorems/11f4a4e7-3b82-5562-aa3f-19b2329d9a9b
-- title:
--   Global Theory: exists common denominator
-- statement:
--   The Global Theory construction uses the exists common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonDenominatorIsIntegral.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonDenominatorIsIntegral.lean#L7-L22

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_01.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorIsIntegral
import Theorems.hex_d2.hex_b7.Thm_GlobalTheory_AbLaw_FibreLift_exists_common_denominator
import Theorems.hex_16.hex_43.Thm_GlobalTheory_CommonDenominatorForFinset_exists_common_denominator
import Theorems.hex_c5.hex_fc.Thm_GlobalTheory_NoetherPrimitive_exists_common_denominator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory

theorem GlobalTheory.exists_common_denominator (E : Type) [Field E] [NumberField E] (n : ℕ) (f : Fin n → E) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, IsIntegral ℤ ((d : E) * f j) := by sorry
