-- Prove2me | Theorems.hex_00.hex_f0.Thm_GlobalTheory_SubQuotChTwo_trace_mul_eq_blocks
-- name    : GlobalTheory.SubQuotChTwo.trace_mul_eq_blocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:00.426407+00:00
-- url     : https://prove2.me/theorems/00f020bd-d8e9-5ec5-85d3-9e4e3370fd51
-- title:
--   Sub Quot Ch Two: trace mul eq blocks
-- statement:
--   The Sub Quot Ch Two construction uses the trace mul eq blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcExtensionTraceChernForms.lean#L90-L99

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubQuotChTwo
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.SubQuotChTwo.trace_mul_eq_blocks (H K K' : Matrix (m ⊕ l) (m ⊕ l) ℂ) :
    (K * K').trace = (blockSS H K * blockSS H K').trace + (blockSQ H K * blockQS K').trace +
      (blockQS K * blockSQ H K').trace + (blockQQ H K * blockQQ H K').trace := by sorry
