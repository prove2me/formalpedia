-- Prove2me | Theorems.hex_0a.hex_a2.Thm_CrystallineSemistableComparison_crystallineComparison_PinP_close_dvd
-- name    : CrystallineSemistableComparison.crystallineComparison.PinP.close_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:54:48.318914+00:00
-- url     : https://prove2.me/theorems/0aa24f9a-7fe1-5e9e-9814-442205527555
-- title:
--   Pin P: close dvd
-- statement:
--   The Pin P construction uses the close dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/RootsUnityPullback/TeichDvd.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/RootsUnityPullback/TeichDvd.lean#L13-L35

import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Definitions.hex_a0.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_TeichDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.crystallineComparison.PinP.close_dvd (r : Res l K) [FiniteDimensional ℚ_[l] K] (f : ℕ) (hf : 0 < f) :
    ∃ N : ℕ, f ∣ N ∧ ∀ x : OK l K,
      ‖((okToOC l K x ^ l ^ N - PreTilt.untilt (r.s (r.ρ x)) : OC l) : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ := by sorry
