-- Prove2me | Theorems.hex_3a.hex_8c.Thm_GlobalTheory_UnipRadThree_isUnipStd_of_mem_unipRad
-- name    : GlobalTheory.UnipRadThree.isUnipStd_of_mem_unipRad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:59.366942+00:00
-- url     : https://prove2.me/theorems/3a8c789e-6f54-5828-9527-0bca21c73e52
-- title:
--   Unip Rad Three: is Unip Std of mem unip Rad
-- statement:
--   The Unip Rad Three construction uses the is Unip Std of mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandard.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandard.lean#L19-L37

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandard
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
open GlobalTheory GlobalTheory.UnipRadThree

theorem GlobalTheory.UnipRadThree.isUnipStd_of_mem_unipRad : ∀ (k : Type) [Field k] (d : ℕ) (h2 : 2 ≤ d) (u : GL (Fin d) k),
    u ∈ unipRad k (place3 h2) → GlobalTheory.JacBlock₂.IsUnipStd u := by sorry
