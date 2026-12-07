-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.isClosed_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:25.286926+00:00
-- url     : https://prove2.me/submissions/ce4ba501-7a46-4bd1-9fcf-e8529c3e07b4

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
namespace GlobalTheory.CompanionTheory.ModularTiling
theorem _root_.solution : IsClosed (𝒟 : Set ℍ) := by
  have h1 : IsClosed {z : ℍ | 1 ≤ normSq (z : ℂ)} :=
    isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
  have h2 : IsClosed {z : ℍ | |z.re| ≤ (1 : ℝ) / 2} :=
    isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const
  exact h1.inter h2
end GlobalTheory.CompanionTheory.ModularTiling
