-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.exists_form_hasVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:21.917932+00:00
-- url     : https://prove2.me/submissions/0ff6ae8d-c90d-460b-ac55-71f30c9e88a4

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_3a.hex_31.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_ExistsFormWithValuation
import Definitions.hex_98.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFormDefiningValue
import Theorems.hex_6e.hex_72.Thm_MultiProjectiveCoordinates_exists_form_with_valuation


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
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω), Birational y → IsRelevant (mCoordIdeal y) → ∀ (a : K → ℤ) (s : Ω), ∃ h : MRing ι, IsFormOff (mCoordIdeal y) h ∧ ∀ (𝕜 : Type) [Field 𝕜] (z : (Σ k, ι k) → 𝕜), aeval z h ≠ 0 → ∃ w, HasVal y a s z w :=
  @MultiProjectiveCoordinates.exists_form_with_valuation
end GlobalTheory.CompanionTheory.Ar.Small
