-- Prove2me | Theorems.hex_0e.hex_cb.Thm_GlobalTheory_CompanionTheory_GodementFE_slice_line
-- name    : GlobalTheory.CompanionTheory.GodementFE.slice_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:24.431463+00:00
-- url     : https://prove2.me/theorems/0ecbd096-edd1-5a77-ba9a-e852fd8f8807
-- title:
--   Godement FE: slice line
-- statement:
--   The Godement FE construction uses the slice line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L375-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L375-L386

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.slice_line (f : SchwartzMap (Fin 2 → ℂ) ℂ) (e x u : ℂ) :
    HasLineDerivAt ℝ (fun u : ℂ => f ![x, u]) ((LineDeriv.lineDerivOp (![0, e] : Fin 2 → ℂ) f) ![x, u]) u e := by sorry
