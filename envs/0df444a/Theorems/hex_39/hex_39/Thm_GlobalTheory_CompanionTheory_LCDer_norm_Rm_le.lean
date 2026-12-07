-- Prove2me | Theorems.hex_39.hex_39.Thm_GlobalTheory_CompanionTheory_LCDer_norm_Rm_le
-- name    : GlobalTheory.CompanionTheory.LCDer.norm_Rm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:13.606563+00:00
-- url     : https://prove2.me/theorems/3939c98b-608a-5350-9464-e664d74b0263
-- title:
--   LCDer: norm Rm le
-- statement:
--   The LCDer construction uses the norm Rm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L78-L83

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

theorem GlobalTheory.CompanionTheory.LCDer.norm_Rm_le (M : complexMatrix3) : ‖Rm M‖ ≤ ‖mulB‖ * ‖M‖ := by sorry
