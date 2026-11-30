-- Prove2me | solution 1 for GlobalTheory.GaugeVolFixer.exp_isoL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:12:36.94887+00:00
-- url     : https://prove2.me/submissions/b9b4456c-7e75-4539-bbbb-8ff3b3bfb5b9

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
import Theorems.hex_d4.hex_0e.Thm_GlobalTheory_GaugeVolFixer_isoL_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}
namespace GlobalTheory.GaugeVolFixer
theorem _root_.solution (x : lieE (U1 k)) :
    NormedSpace.exp (unrealify ((isoL k r x : lieE (SW k r)) :
      EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) =
      iota (r := r) (NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (Fin k × Fin k × Bool)))) := by
  rw [isoL_coe, Lc_apply, unrealify_RLm, exp_cE]
end GlobalTheory.GaugeVolFixer
