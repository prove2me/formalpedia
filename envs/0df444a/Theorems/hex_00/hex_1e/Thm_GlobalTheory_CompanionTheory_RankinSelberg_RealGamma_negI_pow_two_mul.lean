-- Prove2me | Theorems.hex_00.hex_1e.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_negI_pow_two_mul
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.negI_pow_two_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:18.020398+00:00
-- url     : https://prove2.me/theorems/001ea21d-f46c-523a-8d2f-56467e5bc901
-- title:
--   Real Gamma: neg I pow two mul
-- statement:
--   The Real Gamma construction uses the neg I pow two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L70-L71

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma

theorem GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.negI_pow_two_mul (k : ℕ) : (-I) ^ (2 * k) = (-1 : ℂ) ^ k := by sorry
