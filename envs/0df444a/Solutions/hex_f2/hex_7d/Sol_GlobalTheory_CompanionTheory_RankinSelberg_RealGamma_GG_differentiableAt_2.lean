-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.GG_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:10.871928+00:00
-- url     : https://prove2.me/submissions/ff0d0d49-768e-4775-9c58-a8a5538a883c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_48.hex_bd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaC_differentiableAt
import Theorems.hex_43.hex_77.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_shift_differentiableAt
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ad3.R.GG k) s :=
  (gammaC_differentiableAt hs).mul (shift_differentiableAt hk hs)
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
