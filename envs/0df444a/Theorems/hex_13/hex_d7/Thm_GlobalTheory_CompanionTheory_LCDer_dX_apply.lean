-- Prove2me | Theorems.hex_13.hex_d7.Thm_GlobalTheory_CompanionTheory_LCDer_dX_apply
-- name    : GlobalTheory.CompanionTheory.LCDer.dX_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:47:28.531062+00:00
-- url     : https://prove2.me/theorems/13d7a107-e078-56f5-870c-8604e2ed4f3e
-- title:
--   LCDer: d X apply
-- statement:
--   The LCDer construction uses the d X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L452-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasDerivative.lean#L452-L465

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

theorem GlobalTheory.CompanionTheory.LCDer.dX_apply (Q : Sw) (h : M22) (t : ℂ) {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0)
    (p : (Fin 2 → ℂ) × ℂ) (m : complexMatrix3) :
    dX Q h t M p m = ∑ i, ∑ j, (ell M i j m * (fX (PH i j Q) h t M p - if i = j then fX Q h t M p else 0) +
      ellc M i j m * (fX (PA i j Q) h t M p - if i = j then fX Q h t M p else 0)) := by sorry
