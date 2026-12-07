-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegralWeight.exp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:10.783735+00:00
-- url     : https://prove2.me/submissions/171219d5-f102-488b-aa3a-75864a308b2f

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
namespace GlobalTheory.CompanionTheory.HalfIntegralWeight
theorem _root_.solution (c x y : ℝ) :
    cexp (2 * π * I * c * ((x : ℂ) + y * I)) =
      cexp (((2 * π * c * x : ℝ) : ℂ) * I) * (Real.exp (-(2 * π * c * y)) : ℂ) := by
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  have h : I * I = -1 := I_mul_I
  linear_combination (2 * π * c * y : ℂ) * h
end GlobalTheory.CompanionTheory.HalfIntegralWeight
