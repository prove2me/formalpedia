-- Prove2me | Theorems.hex_0d.hex_65.Thm_GlobalTheory_T_chernAt_two_eq_ofValuesTwo_chernTwo
-- name    : GlobalTheory.T.chernAt_two_eq_ofValuesTwo_chernTwo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:23:37.39558+00:00
-- url     : https://prove2.me/theorems/0d65ad7d-1528-56fa-8717-c94e5c813acf
-- title:
--   T: chern At two eq of Values Two chern Two
-- statement:
--   The T construction uses the chern At two eq of Values Two chern Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_cd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chernAt_two_eq_ofValuesTwo_chernTwo : ∀ {n : ℕ} (G : V n → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (v : V n), chernAt G v 2 = ofValuesTwo (chernTwo G v) := by sorry
