-- Prove2me | solution 3 for GlobalTheory.GaugeVolFixer.continuous_iM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:11.292704+00:00
-- url     : https://prove2.me/submissions/f1fdb714-a6f7-4aca-9416-af3224436b38

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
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
theorem solution : Continuous (iM k r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
