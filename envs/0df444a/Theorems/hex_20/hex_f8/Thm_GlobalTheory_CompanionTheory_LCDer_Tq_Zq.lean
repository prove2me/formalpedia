-- Prove2me | Theorems.hex_20.hex_f8.Thm_GlobalTheory_CompanionTheory_LCDer_Tq_Zq
-- name    : GlobalTheory.CompanionTheory.LCDer.Tq_Zq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:10.423816+00:00
-- url     : https://prove2.me/theorems/20f81009-7845-5a0f-a584-a1d48f7bc829
-- title:
--   LCDer: Tq Zq
-- statement:
--   The LCDer construction uses the Tq Zq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L288-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L288-L300

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer

theorem GlobalTheory.CompanionTheory.LCDer.Tq_Zq {h : M22} {t : ℂ} (hh : (Matrix.of h).det ≠ 0) (ht : t ≠ 0) (p : (Fin 2 → ℂ) × ℂ) :
    Tq h t (Zq h t p) = p := by sorry
