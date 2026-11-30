-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocDensCorank.locDensCorank_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:56.122315+00:00
-- url     : https://prove2.me/submissions/05435746-f921-420b-b399-2c1d01b83c70

import Mathlib
import Definitions.hex_f2.hex_19.Def_Formalism_PeriodIntegrals_LocDensCorank
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_b3.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EulerFactorTwo
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
import Definitions.hex_0c.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_LocDensCorankOfCounts
import Theorems.hex_cb.hex_66.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_locDensCorank_of
import Theorems.hex_9f.hex_8c.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_congruence_density


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank
namespace PI.UnitaryGroupMassFormula.LocDensCorank
theorem _root_.solution (hF : FieldCount) (hS : SplitCount) : PI.LocDensCorank.LocDensCorank := by
  exact locDensCorank_of congruence_density hF hS
end PI.UnitaryGroupMassFormula.LocDensCorank
