-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.shiftH_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:27.785584+00:00
-- url     : https://prove2.me/submissions/41ea7849-c33e-4110-b5b9-5044e4edb61a

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_c7.hex_3d.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_HermitianLineShiftProperties
import Definitions.hex_db.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianLineShiftProperties
import Theorems.hex_81.hex_83.Thm_MultiProjectiveCoordinates_shiftH_smooth_nef_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (A : HermLine ι) (t Λ : ℝ), (IsSmoothHerm A → IsSmoothHerm (shiftH A t)) ∧ (IsNefH P A → IsNefH P (shiftH A t)) ∧ (IsGenH P A Λ → IsGenH P (shiftH A t) (Λ * Real.exp (-t))) :=
  @MultiProjectiveCoordinates.shiftH_smooth_nef_gen
end GlobalTheory.CompanionTheory.Ar.Small
