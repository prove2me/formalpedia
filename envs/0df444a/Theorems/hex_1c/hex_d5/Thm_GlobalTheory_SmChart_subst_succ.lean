-- Prove2me | Theorems.hex_1c.hex_d5.Thm_GlobalTheory_SmChart_subst_succ
-- name    : GlobalTheory.SmChart.subst_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:09.654602+00:00
-- url     : https://prove2.me/theorems/1cd57047-79a5-52a5-8c2e-7cf7036ff398
-- title:
--   Sm Chart: subst succ
-- statement:
--   The Sm Chart construction uses the subst succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictlySemistableChartAtOfSmooth.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictlySemistableChartAtOfSmooth.lean#L13-L13

import Mathlib
import Definitions.hex_05.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsStrictlySemistableIff
import Definitions.hex_c4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictlySemistableChartAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.SmChart
open MvPolynomial

theorem GlobalTheory.SmChart.subst_succ {O : Type} [CommRing O] (ϖ : O) (n : ℕ) (j : Fin n) : subst ϖ n j.succ = X j := by sorry

attribute [defeq] GlobalTheory.SmChart.subst_succ
