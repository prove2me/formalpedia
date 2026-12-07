-- Prove2me | Theorems.hex_19.hex_40.Thm_GlobalTheory_CompanionTheory_SecFubini_blk_eq
-- name    : GlobalTheory.CompanionTheory.SecFubini.blk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:55.343664+00:00
-- url     : https://prove2.me/theorems/19409e41-10f2-5115-8e50-4b8a5617d2cb
-- title:
--   Sec Fubini: blk eq
-- statement:
--   The Sec Fubini construction uses the blk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L39-L41

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.blk_eq (x : Fin 2 → ℂ) : blk x = nb x + blk 0 := by sorry
