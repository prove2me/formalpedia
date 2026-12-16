-- Prove2me | Theorems.hex_28.hex_48.Thm_GlobalTheory_IntFormsRank_smul_eq_algebraMap_smul
-- name    : GlobalTheory.IntFormsRank.smul_eq_algebraMap_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:12:37.286837+00:00
-- url     : https://prove2.me/theorems/2848f5cd-8b22-58c4-8bfc-f7c583017807
-- title:
--   Int Forms Rank: smul eq algebra Map smul
-- statement:
--   The Int Forms Rank construction uses the smul eq algebra Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFormsSpanInvariant.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFormsSpanInvariant.lean#L10-L11

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
import Definitions.hex_77.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormsSpanInvariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IntFormsRank
variable {LL : Type} [Field LL] [NumberField LL] {n : ℕ}

theorem GlobalTheory.IntFormsRank.smul_eq_algebraMap_smul (r : 𝓞 LL) (z : Fin n → LL) : r • z = (algebraMap (𝓞 LL) LL r) • z := by sorry
