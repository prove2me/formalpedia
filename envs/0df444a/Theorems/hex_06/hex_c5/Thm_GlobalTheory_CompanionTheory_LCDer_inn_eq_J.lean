-- Prove2me | Theorems.hex_06.hex_c5.Thm_GlobalTheory_CompanionTheory_LCDer_inn_eq_J
-- name    : GlobalTheory.CompanionTheory.LCDer.inn_eq_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:35.071378+00:00
-- url     : https://prove2.me/theorems/06c57eae-9f83-51dc-80b7-778a92924e84
-- title:
--   LCDer: inn eq J
-- statement:
--   The LCDer construction uses the inn eq J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L138-L140

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer

theorem GlobalTheory.CompanionTheory.LCDer.inn_eq_J (Q : Sw) (M : complexMatrix3) (hM : (Matrix.of M).det ≠ 0) (h : M22) (t : ℂ) :
    inn Q (gl M hM) (Matrix.of h) t = J Q M h t := by sorry
