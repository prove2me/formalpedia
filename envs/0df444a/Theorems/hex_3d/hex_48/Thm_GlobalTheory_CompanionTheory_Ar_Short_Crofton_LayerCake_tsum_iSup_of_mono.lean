-- Prove2me | Theorems.hex_3d.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_tsum_iSup_of_mono
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.tsum_iSup_of_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:17:15.388749+00:00
-- url     : https://prove2.me/theorems/3d48e40f-c415-5c1c-ba15-e9dfba732f8c
-- title:
--   Layer Cake: tsum i Sup of mono
-- statement:
--   The Layer Cake construction uses the tsum i Sup of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L157-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L157-L162

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.tsum_iSup_of_mono {ι : Type} (f : ℕ → ι → ℝ≥0∞) (hf : ∀ i, Monotone fun k => f k i) :
    ∑' i, ⨆ k, f k i = ⨆ k, ∑' i, f k i := by sorry
