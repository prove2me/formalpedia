-- Prove2me | Theorems.hex_1e.hex_a4.Thm_GlobalTheory_RealZeroNearOne_order_ne_top
-- name    : GlobalTheory.RealZeroNearOne.order_ne_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:17:17.731673+00:00
-- url     : https://prove2.me/theorems/1ea42598-b572-4000-8637-6623812a3f97
-- title:
--   Real Zero Near One: order ne top
-- statement:
--   The Real Zero Near One construction uses the order ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrderNeTop.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/OrderNeTop.lean#L13-L18

import Mathlib
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivDirichletLFunctionLocalZeroSumStatement
import Definitions.hex_17.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegReLogDerivPrincipalLFunctionLeStatement
import Definitions.hex_10.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegSumLogDerivNonneg
import Definitions.hex_e0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrderNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.RealZeroNearOne

theorem GlobalTheory.RealZeroNearOne.order_ne_top {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) (z : ℂ) :
    analyticOrderAt (LFunction χ) z ≠ ⊤ := by sorry
