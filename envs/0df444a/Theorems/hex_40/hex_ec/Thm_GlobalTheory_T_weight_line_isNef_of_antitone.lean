-- Prove2me | Theorems.hex_40.hex_ec.Thm_GlobalTheory_T_weight_line_isNef_of_antitone
-- name    : GlobalTheory.T.weight_line_isNef_of_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:34:47.823878+00:00
-- url     : https://prove2.me/theorems/40ec75c2-79f7-5d39-bf87-da2db0f0f0c6
-- title:
--   T: weight line is Nef of antitone
-- statement:
--   The T construction uses the weight line is Nef of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineIsNefOfAntitoneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineIsNefOfAntitoneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitone
import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_54.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitoneStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_line_isNef_of_antitone : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ) (lam : ι → Fin N → ℤ), (∀ τ (a b : Fin N), a ≤ b → lam τ b ≤ lam τ a) → (wtLine lam).IsNef (dimFl ι N) := by sorry
