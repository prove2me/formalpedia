-- Prove2me | Theorems.hex_45.hex_ed.Thm_GlobalTheory_T_finite_and_away_formula
-- name    : GlobalTheory.T.finite_and_away_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:53.471912+00:00
-- url     : https://prove2.me/theorems/45ed2d03-ec40-5e21-bafd-53904fdbe69f
-- title:
--   T: finite and away formula
-- statement:
--   The T construction uses the finite and away formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAndAwayFormulaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAndAwayFormulaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormula
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_d9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormulaStatement
import Theorems.hex_32.hex_4b.Thm_GlobalTheory_Adopt_finite_and_away_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_and_away_formula : SetAt → FinK → AwayK → FP @Comparison₂ := by sorry
