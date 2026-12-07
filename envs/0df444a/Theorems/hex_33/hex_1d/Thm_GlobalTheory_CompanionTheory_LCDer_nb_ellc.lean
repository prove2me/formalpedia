-- Prove2me | Theorems.hex_33.hex_1d.Thm_GlobalTheory_CompanionTheory_LCDer_nb_ellc
-- name    : GlobalTheory.CompanionTheory.LCDer.nb_ellc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:38.061192+00:00
-- url     : https://prove2.me/theorems/331de9f1-8d89-5b58-bdde-492c79e9291e
-- title:
--   LCDer: nb ellc
-- statement:
--   The LCDer construction uses the nb ellc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L129-L130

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

theorem GlobalTheory.CompanionTheory.LCDer.nb_ellc {M M' : complexMatrix3} (h : M' ∈ nb M) (i j : Fin 3) : ‖ellc M' i j‖ ≤ ‖mul3‖ * (‖minv M‖ + 1) := by sorry
