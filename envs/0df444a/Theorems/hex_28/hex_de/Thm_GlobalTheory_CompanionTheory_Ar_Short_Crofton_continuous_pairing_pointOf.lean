-- Prove2me | Theorems.hex_28.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_continuous_pairing_pointOf
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.continuous_pairing_pointOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:32.936972+00:00
-- url     : https://prove2.me/theorems/28de9f5f-d9fd-5fd7-849a-2d5fda626c05
-- title:
--   Crofton: continuous pairing point Of
-- statement:
--   The Crofton construction uses the continuous pairing point Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LogGapMeasurableScaleStable.lean#L15-L19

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

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.continuous_pairing_pointOf (h : HermNorm n) (u : Fin n → ℂ) :
    Continuous fun y : EuclideanSpace ℂ (Fin n) => ∑ j, u j * h.pointOf y j := by sorry
