-- Prove2me | Theorems.hex_31.hex_6d.Thm_GlobalTheory_QuotientNormCoisometry_ipa_tie
-- name    : GlobalTheory.QuotientNormCoisometry.ipa_tie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:10.762784+00:00
-- url     : https://prove2.me/theorems/316dcf5c-540a-57cc-b611-3da8609e2e0c
-- title:
--   Quotient Norm Coisometry: ipa tie
-- statement:
--   The Quotient Norm Coisometry construction uses the ipa tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitePartIdentity.lean#L112-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitePartIdentity.lean#L112-L140

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormula
import Definitions.hex_49.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePartIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.QuotientNormCoisometry
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize

theorem GlobalTheory.QuotientNormCoisometry.ipa_tie : Bundle → SetAt → InfK → IPa @Comparison₂ := by sorry
