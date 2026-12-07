-- Prove2me | Theorems.hex_29.hex_e6.Thm_GlobalTheory_CompanionTheory_EisensteinPoissonSummation_swap
-- name    : GlobalTheory.CompanionTheory.EisensteinPoissonSummation.swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:55.618325+00:00
-- url     : https://prove2.me/theorems/29e6b9fb-b155-560c-86cc-48357383cfc3
-- title:
--   Eisenstein Poisson Summation: swap
-- statement:
--   The Eisenstein Poisson Summation construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCuspZeroFourierExpansion.lean#L55-L71

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_b2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCuspZeroFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisensteinPoissonSummation

theorem GlobalTheory.CompanionTheory.EisensteinPoissonSummation.swap (b : ℕ → ℂ) (Q : ℤ → ℂ) (hb : Summable fun d : ℕ => ‖b d‖ * (d : ℝ) ^ 2)
    (hQ : Summable fun n : ℤ => ‖Q n‖) :
    ∑' d : ℕ, b d * ∑' n : ℤ, RR n d * Q n = ∑' n : ℤ, (∑' d : ℕ, b d * RR n d) * Q n := by sorry
