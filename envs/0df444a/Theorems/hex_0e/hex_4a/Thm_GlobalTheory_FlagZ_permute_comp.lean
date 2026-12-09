-- Prove2me | Theorems.hex_0e.hex_4a.Thm_GlobalTheory_FlagZ_permute_comp
-- name    : GlobalTheory.FlagZ.permute_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:14:35.065953+00:00
-- url     : https://prove2.me/theorems/0e4a63cf-de22-5bd0-84eb-e3ddb98485b7
-- title:
--   Flag Z: permute comp
-- statement:
--   The Flag Z construction uses the permute comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLinePermuteIndex.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfInterGrLinePermuteIndex.lean#L19-L22

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_0f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagZ.permute_comp (a b : ι → ι) : permute (N := N) a ≫ permute b = permute fun τ => a (b τ) := by sorry
