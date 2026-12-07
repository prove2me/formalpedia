-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.Dt_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:55:31.568123+00:00
-- url     : https://prove2.me/submissions/8546c385-e86d-44d3-9175-3e40783aa61c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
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
theorem solution (g h : G2) : Dt (g * h) = Dt g * Dt h := by 
  simp [Dt, md, map_mul]
