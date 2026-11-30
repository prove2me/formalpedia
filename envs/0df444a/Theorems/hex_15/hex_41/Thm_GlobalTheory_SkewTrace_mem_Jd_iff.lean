-- Prove2me | Theorems.hex_15.hex_41.Thm_GlobalTheory_SkewTrace_mem_Jd_iff
-- name    : GlobalTheory.SkewTrace.mem_Jd_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:09:21.459918+00:00
-- url     : https://prove2.me/theorems/15413475-5309-501a-9c40-c0e2e1dcce38
-- title:
--   Skew Trace: mem Jd iff
-- statement:
--   The Skew Trace construction uses the mem Jd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L19-L28

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.SkewTrace.mem_Jd_iff (y : E) : y ∈ Jd E ↔ ∀ b : 𝓞 E, ∃ m : ℤ, Algebra.trace ℚ E (y * b) = m := by sorry
