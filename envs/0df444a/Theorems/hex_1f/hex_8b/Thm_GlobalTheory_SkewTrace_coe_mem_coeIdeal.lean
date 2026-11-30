-- Prove2me | Theorems.hex_1f.hex_8b.Thm_GlobalTheory_SkewTrace_coe_mem_coeIdeal
-- name    : GlobalTheory.SkewTrace.coe_mem_coeIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:08:58.349681+00:00
-- url     : https://prove2.me/theorems/1f8b2c1f-cc1a-5bad-98b9-0dfafefeb0c3
-- title:
--   Skew Trace: coe mem coe Ideal
-- statement:
--   The Skew Trace construction uses the coe mem coe Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L58-L59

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

theorem GlobalTheory.SkewTrace.coe_mem_coeIdeal {P : Ideal (𝓞 E)} {a : 𝓞 E} (ha : a ∈ P) : (a : E) ∈ (P : FractionalIdeal (𝓞 E)⁰ E) := by sorry
