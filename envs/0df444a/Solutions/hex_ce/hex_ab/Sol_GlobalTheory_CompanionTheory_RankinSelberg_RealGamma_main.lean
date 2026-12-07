-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:10.047021+00:00
-- url     : https://prove2.me/submissions/32855c38-55c8-4661-a4eb-3f6218ec7dcb

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_GG_differentiableAt
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_GG_ne_zero
import Theorems.hex_ab.hex_80.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gamR_differentiableAt
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gamma_identity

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
namespace GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem _root_.solution : Ad3.R.RealPlaceGammaFactors := by
  intro k δ hk
  refine ⟨fun s hs => (GG_differentiableAt hk hs).differentiableWithinAt,
    fun s hs => GG_ne_zero hk hs,
    fun s hs => (gamR_differentiableAt hk δ hs).differentiableWithinAt,
    fun s hs => gamma_identity hk δ hs⟩
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
