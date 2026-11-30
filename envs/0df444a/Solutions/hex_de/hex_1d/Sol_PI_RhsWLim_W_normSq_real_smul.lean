-- Prove2me | solution 1 for PI.RhsWLim.W.normSq_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T09:20:50.751169+00:00
-- url     : https://prove2.me/submissions/9d845758-3b01-4860-8ec8-db3d7f75ed1b

import Mathlib
import Definitions.hex_ae.hex_dc.Def_Formalism_PeriodIntegrals_RhsWLim
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_45.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushH
import Definitions.hex_62.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI PI.RhsWLim PI.RhsWLim.W
open PI.RhsWLim
variable {k : ℕ}
namespace PI.RhsWLim.W
theorem _root_.solution (t : ℝ) (z : ℂ) : Complex.normSq (t • z) = t ^ 2 * Complex.normSq z := by
  rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring
end PI.RhsWLim.W
