-- Prove2me | Theorems.hex_01.hex_ae.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_ph_tri_le
-- name    : GlobalTheory.CompanionTheory.GodementFE.norm_ph_tri_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:16.724688+00:00
-- url     : https://prove2.me/theorems/01ae3997-0df0-59ee-a98a-d87c9910f22a
-- title:
--   Godement FE: norm ph tri le
-- statement:
--   The Godement FE construction uses the norm ph tri le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerGL2LeIntegral.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWhittakerGL2LeIntegral.lean#L25-L31

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.norm_ph_tri_le (n : ℤ) (z : ℂ) : ‖ph n z‖ ≤ 1 := by sorry
