-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBound.tsum_gauss_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:23:48.41378+00:00
-- url     : https://prove2.me/submissions/f934031b-d983-4b1b-a238-54bc63a6c44e

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
import Theorems.hex_d1.hex_78.Thm_GlobalTheory_CompanionTheory_ThetaBound_sum_range_gauss_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
namespace GlobalTheory.CompanionTheory.ThetaBound
theorem _root_.solution {a : ℝ} (ha : 0 < a) :
    ∑' i : ℕ, Real.exp (-a * ((i : ℝ) + 1) ^ 2) ≤ √(π / a) / 2 :=
  Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le) (sum_range_gauss_le ha)
end GlobalTheory.CompanionTheory.ThetaBound
