-- Prove2me | solution 1 for PI.OrbBoundFW.tsum_le_tsum_of_nonneg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:01.637284+00:00
-- url     : https://prove2.me/submissions/00f2f63a-ba0d-4f54-9e2d-c73ce8a8f666

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {f g : ℕ → ℝ} (hf0 : ∀ e, 0 ≤ f e) (hle : ∀ e, f e ≤ g e) (hg : Summable g) :
    ∑' e, f e ≤ ∑' e, g e := by
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hle hg
  first
    | exact Summable.tsum_le_tsum hle hfs hg
    | exact tsum_le_tsum hle hfs hg
end PI.OrbBoundFW
