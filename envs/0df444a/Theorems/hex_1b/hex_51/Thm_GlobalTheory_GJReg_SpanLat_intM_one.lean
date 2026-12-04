-- Prove2me | Theorems.hex_1b.hex_51.Thm_GlobalTheory_GJReg_SpanLat_intM_one
-- name    : GlobalTheory.GJReg.SpanLat.intM_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:25:36.158775+00:00
-- url     : https://prove2.me/theorems/1b5141e4-e0f1-58c5-b68f-cd17b75bd4fc
-- title:
--   Span Lat: int M one
-- statement:
--   The Span Lat construction uses the int M one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L37-L40

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_b7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupportStatement
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactorStatement
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletionStatement
import Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpanStatement
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatricesStatement
import Definitions.hex_ec.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombination
import Theorems.hex_9f.hex_52.Thm_GlobalTheory_SplitHecke_intM_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GJReg
open GlobalTheory.GJReg.SpanLat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.GJReg.SpanLat.intM_one : (1 : Matrix (Fin n) (Fin n) k) ∈ intM k (Fin n) (Fin n) := by sorry
