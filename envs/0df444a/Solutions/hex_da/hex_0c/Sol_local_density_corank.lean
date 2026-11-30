-- Prove2me | solution 1 for local_density_corank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:19:12.004362+00:00
-- url     : https://prove2.me/submissions/db4a8988-c555-4eda-a179-116a33eb66d8

import Mathlib
import Definitions.hex_f2.hex_19.Def_Formalism_PeriodIntegrals_LocDensCorank
import Definitions.hex_0c.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_LocDensCorankOfCounts
import Definitions.hex_f7.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_FieldCountHolds
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
import Definitions.hex_17.hex_62.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocDensCorank
import Theorems.hex_69.hex_21.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_fieldCount_holds
import Theorems.hex_fc.hex_73.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_locDensCorank_of_counts
import Theorems.hex_c3.hex_ca.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_splitCount_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.LocDensCorank.LocDensCorank :=
  PI.UnitaryGroupMassFormula.LocDensCorank.locDensCorank_of_counts PI.UnitaryGroupMassFormula.LocDensCorank.fieldCount_holds
    PI.UnitaryGroupMassFormula.LocDensCorank.splitCount_holds
