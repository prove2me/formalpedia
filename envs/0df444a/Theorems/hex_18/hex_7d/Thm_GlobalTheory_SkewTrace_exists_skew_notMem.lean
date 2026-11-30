-- Prove2me | Theorems.hex_18.hex_7d.Thm_GlobalTheory_SkewTrace_exists_skew_notMem
-- name    : GlobalTheory.SkewTrace.exists_skew_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:58:44.734096+00:00
-- url     : https://prove2.me/theorems/187dc488-340d-5cdb-94fe-5f31a1455d18
-- title:
--   Skew Trace: exists skew not Mem
-- statement:
--   The Skew Trace construction uses the exists skew not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceFormDivisibilityCriterion.lean#L80-L94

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

theorem GlobalTheory.SkewTrace.exists_skew_notMem (H : Host E) {P : Ideal (𝓞 E)} (hP : P.IsMaximal) :
    ∃ z ∈ Jd E, cj z = -z ∧ z ∉ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by sorry
