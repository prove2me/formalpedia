-- Prove2me | Theorems.hex_40.hex_bb.Thm_GlobalTheory_CompanionTheory_HalfIntegralWeight_coeff_integral
-- name    : GlobalTheory.CompanionTheory.HalfIntegralWeight.coeff_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:40.88999+00:00
-- url     : https://prove2.me/theorems/40bba7cf-d3d6-5c8d-a8d5-5d0b61c27c98
-- title:
--   Half Integral Weight: coeff integral
-- statement:
--   The Half Integral Weight construction uses the coeff integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L31-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L31-L76

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight

theorem GlobalTheory.CompanionTheory.HalfIntegralWeight.coeff_integral (F : ℝ → ℂ) (a : ℕ → ℂ) (y : ℝ)
    (hs : ∀ x : ℝ, HasSum (fun m : ℕ => a m * cexp (2 * π * I * m * ((x : ℂ) + y * I))) (F x))
    (hsum : Summable fun m : ℕ => ‖a m‖ * Real.exp (-(2 * π * m * y))) (q : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, F x * cexp (-(2 * π * I * q * x)) =
      a q * (Real.exp (-(2 * π * q * y)) : ℂ) := by sorry
