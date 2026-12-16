-- Prove2me | Theorems.hex_35.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_lt_logGap_zero_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.lt_logGap_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:46.606388+00:00
-- url     : https://prove2.me/theorems/35a7a4cb-57f4-5894-be01-40e56a15ca07
-- title:
--   Crofton: lt log Gap zero iff
-- statement:
--   The Crofton construction uses the lt log Gap zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L69-L74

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

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.lt_logGap_zero_iff (h : HermNorm n) {s : ℝ≥0∞} (hs : s ≠ ⊤)
    (y : EuclideanSpace ℂ (Fin n)) : s < logGap h 0 y ↔ y ≠ 0 := by sorry
