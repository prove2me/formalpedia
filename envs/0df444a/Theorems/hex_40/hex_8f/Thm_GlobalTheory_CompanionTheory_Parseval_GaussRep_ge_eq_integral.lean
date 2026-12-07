-- Prove2me | Theorems.hex_40.hex_8f.Thm_GlobalTheory_CompanionTheory_Parseval_GaussRep_ge_eq_integral
-- name    : GlobalTheory.CompanionTheory.Parseval.GaussRep.ge_eq_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:48.126476+00:00
-- url     : https://prove2.me/theorems/408fc7eb-5935-5105-9bcf-1ab1a372f496
-- title:
--   Gauss Rep: ge eq integral
-- statement:
--   The Gauss Rep construction uses the ge eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L72-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AeEqIntegralGau.lean#L72-L108

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep

theorem GlobalTheory.CompanionTheory.Parseval.GaussRep.ge_eq_integral (ε u : ℝ) (hε : 0 < ε) :
    ((ge ε u : ℝ) : ℂ) = ∫ ζ : ℝ, (GlobalTheory.CompanionTheory.Parseval.gau ε ζ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * u : ℝ) : ℂ)) := by sorry
