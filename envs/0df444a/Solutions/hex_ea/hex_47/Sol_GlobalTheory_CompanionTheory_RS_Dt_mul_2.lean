-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RS.Dt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:59.072482+00:00
-- url     : https://prove2.me/submissions/898dac7a-a746-4d98-aebf-a2218f48b546

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_86.hex_c7.Thm_GlobalTheory_CompanionTheory_RS_md_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution (g h : G2) : Dt (g * h) = Dt g * Dt h := by
  show md (GeneralLinearGroup.det (g * h)) = md (GeneralLinearGroup.det g) * md (GeneralLinearGroup.det h)
  rw [map_mul, md_mul]
end GlobalTheory.CompanionTheory.RS
