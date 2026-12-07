-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.norm_ee_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:08.366477+00:00
-- url     : https://prove2.me/submissions/a44286a6-683b-42f1-9cd0-5ae670aabbc0

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution (n : ℤ) (x : ℝ) : ‖ee ((n : ℂ) * (x : ℂ))‖ = 1 := by
  have : ee ((n : ℂ) * (x : ℂ)) = Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.HalfInt
