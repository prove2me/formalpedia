-- Prove2me | Theorems.hex_03.hex_37.Thm_GlobalTheory_QLog_Chart_coeff_mem_of_mem_smul_top
-- name    : GlobalTheory.QLog.Chart.coeff_mem_of_mem_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:51:14.99812+00:00
-- url     : https://prove2.me/theorems/0337591f-a55e-520a-b9d1-d8189099880d
-- title:
--   Chart: coeff mem of mem smul top
-- statement:
--   The Chart construction uses the coeff mem of mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartPresentsLevelsModIdeal.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartPresentsLevelsModIdeal.lean#L16-L23

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneTmulQuotReduction
import Definitions.hex_03.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesLiftQuotient
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomEvalCompEqEvAMap
import Definitions.hex_8f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartPresentsLevelsModIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart

theorem GlobalTheory.QLog.Chart.coeff_mem_of_mem_smul_top {O σ : Type} [CommRing O] (I : Ideal O)
    {h : MvPowerSeries σ O} (hh : h ∈ I • (⊤ : Submodule O (MvPowerSeries σ O))) (α : σ →₀ ℕ) :
    coeff α h ∈ I := by sorry
