-- Prove2me | Theorems.hex_17.hex_5c.Thm_GlobalTheory_T_unitLemma_unramified_product_unitary_groups
-- name    : GlobalTheory.T.unitLemma_unramified_product_unitary_groups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:14:07.264531+00:00
-- url     : https://prove2.me/theorems/175c2b1c-8af2-55c7-9456-6fdeba5f3e82
-- title:
--   T: unit Lemma unramified product unitary groups
-- statement:
--   The T construction uses the unit Lemma unramified product unitary groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnramifiedProductUnitaryGroupsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLemmaUnramifiedProductUnitaryGroupsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroups
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroupsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitLemma_unramified_product_unitary_groups : ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 → (B₁.P * B₂.P).Separable → InvAlg.Identity B₁ B₂ := by sorry
