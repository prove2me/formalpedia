-- Prove2me | Theorems.hex_1a.hex_33.Thm_GlobalTheory_CompanionTheory_MajGm_lint_rows
-- name    : GlobalTheory.CompanionTheory.MajGm.lint_rows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:32.421207+00:00
-- url     : https://prove2.me/theorems/1a33651a-c6ff-5108-89af-2ff92ff25371
-- title:
--   Maj Gm: lint rows
-- statement:
--   The Maj Gm construction uses the lint rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L81-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L81-L100

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm

theorem GlobalTheory.CompanionTheory.MajGm.lint_rows (F : M22 → ENNReal) (hF : Measurable F) :
    ∫⁻ h, F h = ∫⁻ a : ℂ × ℂ, ∫⁻ v : ℂ, ∫⁻ y : ℂ, F ![![a.1, a.2], ![v, y]] := by sorry
