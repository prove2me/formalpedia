-- Prove2me | Theorems.hex_04.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_logGap_basic
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.logGap_basic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:13.368501+00:00
-- url     : https://prove2.me/theorems/046e83b9-4584-5a23-acdb-764bf431baa0
-- title:
--   Crofton: log Gap basic
-- statement:
--   The Crofton construction uses the log Gap basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L107-L112

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_ae.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LogGapMeasurableScaleStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
noncomputable section
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.logGap_basic : ∀ (n : ℕ) (h : HermNorm n) (u : Fin n → ℂ),
    Measurable (logGap h u) ∧
      ∀ s : ℝ≥0∞, IsOpen {y | s < logGap h u y} ∧ IsScaleStable {y | s < logGap h u y} := by sorry
