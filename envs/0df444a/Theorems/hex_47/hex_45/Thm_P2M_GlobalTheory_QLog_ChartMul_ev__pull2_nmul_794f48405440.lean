-- Prove2me | Theorems.hex_47.hex_45.Thm_P2M_GlobalTheory_QLog_ChartMul_ev__pull2_nmul_794f48405440
-- name    : P2M_GlobalTheory_QLog_ChartMul_ev__pull2_nmul_794f48405440
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:06.84825+00:00
-- url     : https://prove2.me/theorems/47459bae-755c-5d19-8476-4ea76f983101
-- title:
--   P2 M Global Theory QLog Chart Mul ev  pull2 nmul 794f48405440: P2 M Global Theory QLog Chart Mul ev  pull2 nmul 794f48405440
-- statement:
--   The P2 M Global Theory QLog Chart Mul ev  pull2 nmul 794f48405440 construction uses the P2 M Global Theory QLog Chart Mul ev  pull2 nmul 794f48405440 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L143-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L143-L189

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_b4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebraStatement
import Definitions.hex_44.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartNatMultipleEvalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.ChartMul
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem P2M_GlobalTheory_QLog_ChartMul_ev__pull2_nmul_794f48405440 (c : QLog.Chart G d) (n k : ℕ) (s : MvPowerSeries (Fin d ⊕ Fin d) O) :
    c.ev₂ n (pull2 (nmul c.μ k) s) = pullbackTwo (mulBy O (G.A n) k) (c.ev₂ n s) := by sorry

alias «GlobalTheory».«QLog».«ChartMul».«ev₂_pull2_nmul» := P2M_GlobalTheory_QLog_ChartMul_ev__pull2_nmul_794f48405440
