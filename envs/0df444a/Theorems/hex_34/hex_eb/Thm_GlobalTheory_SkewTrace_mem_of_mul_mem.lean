-- Prove2me | Theorems.hex_34.hex_eb.Thm_GlobalTheory_SkewTrace_mem_of_mul_mem
-- name    : GlobalTheory.SkewTrace.mem_of_mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:09:21.342585+00:00
-- url     : https://prove2.me/theorems/34eb4937-94c9-5cb5-ab9f-93bd07252267
-- title:
--   Skew Trace: mem of mul mem
-- statement:
--   The Skew Trace construction uses the mem of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L61-L69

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
local notation "cj" => IsCMField.complexConj E

theorem GlobalTheory.SkewTrace.mem_of_mul_mem {P : Ideal (𝓞 E)} (hP : P.IsMaximal) {e : 𝓞 E} (he : e ∉ P) {z : E} (hz : z ∈ Jd E)
    (hez : (e : E) * z ∈ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E) : z ∈ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by sorry
