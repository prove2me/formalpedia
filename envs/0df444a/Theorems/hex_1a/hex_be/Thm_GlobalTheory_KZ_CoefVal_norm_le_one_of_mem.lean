-- Prove2me | Theorems.hex_1a.hex_be.Thm_GlobalTheory_KZ_CoefVal_norm_le_one_of_mem
-- name    : GlobalTheory.KZ.CoefVal.norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:02:04.876224+00:00
-- url     : https://prove2.me/theorems/1abe6c01-f625-5dfb-abf4-6826deff353e
-- title:
--   Coef Val: norm le one of mem
-- statement:
--   The Coef Val construction uses the norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValues.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValues.lean#L22-L24

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Theorems.hex_e3.hex_a3.Thm_PI_LocalEndW_norm_le_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.CoefVal
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.CoefVal.norm_le_one_of_mem (c : Coef l) {x : PadicAlgCl l} (hx : x ∈ c.O) : ‖x‖ ≤ 1 := by sorry
