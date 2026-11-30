-- Prove2me | solution 1 for GlobalTheory.GaugeVolFixer.iM_memb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:23.786672+00:00
-- url     : https://prove2.me/submissions/7cf8dbee-f5dc-467d-9579-b4da07954788

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
import Theorems.hex_c5.hex_40.Thm_GlobalTheory_GaugeVolFixer_continuous_iM
import Theorems.hex_3e.hex_20.Thm_GlobalTheory_GaugeVolFixer_continuous_bM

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
theorem _root_.solution : MeasurableEmbedding (iM k r) :=
  (Function.LeftInverse.isClosedEmbedding (f := bM k r) (fun x => blk_iota (Matrix.of x)) continuous_bM
    continuous_iM).measurableEmbedding
end GlobalTheory.GaugeVolFixer
