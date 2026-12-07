-- Prove2me | solution 1 for GlobalTheory.T.geometric_sum_below_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:42.310531+00:00
-- url     : https://prove2.me/submissions/4bd879d6-36ef-4f7b-a8c8-b4df78efebb8

import Mathlib
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_cd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThresholdStatement
import Theorems.hex_9a.hex_85.Thm_GlobalTheory_CompanionTheory_GeomSum_tsum_zpow_le_rpow_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q s Y : ℝ), 1 < q → 0 < s → 0 < Y → (∑' n : ℤ, (if q ^ n ≤ Y then ENNReal.ofReal (q ^ (s * (n : ℝ))) else 0)) ≤ ENNReal.ofReal (Y ^ s / (1 - q ^ (-s))) := by
  first | exact @GlobalTheory.CompanionTheory.GeomSum.tsum_zpow_le_rpow_div | exact GlobalTheory.CompanionTheory.GeomSum.tsum_zpow_le_rpow_div | (intros; apply GlobalTheory.CompanionTheory.GeomSum.tsum_zpow_le_rpow_div <;> assumption)
end _root_.GlobalTheory.T
