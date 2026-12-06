-- Prove2me | Theorems.hex_3a.hex_7f.Thm_GlobalTheory_T_position_characters_distinct
-- name    : GlobalTheory.T.position_characters_distinct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:24.812006+00:00
-- url     : https://prove2.me/theorems/3a7faaed-df99-5018-b026-2f0b51b8e90c
-- title:
--   T: position characters distinct
-- statement:
--   The T construction uses the position characters distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlotCharactersDistinctStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlotCharactersDistinctStatement.lean#L7-L10

import Mathlib
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_0f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlotCharactersDistinctStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.position_characters_distinct : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (ν : kˣ →* ℂˣ), 2 * n ≠ d → IsUnitaryChar ν → ∀ i i' j j' : Fin 2, (i ≠ j ∨ i' ≠ j') →
    ∃ p : kˣ × kˣ, cellChar₂ k (b2 n d) (chi2 k ν) i i' p ≠ cellChar₂ k (b2 n d) (chi2 k ν) j j' p := by sorry
