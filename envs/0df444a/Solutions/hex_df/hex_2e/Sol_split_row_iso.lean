-- Prove2me | solution 1 for split_row_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:41.628721+00:00
-- url     : https://prove2.me/submissions/be479880-049a-4904-b286-2545d8a20540

import Mathlib
import Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
import Definitions.hex_f1.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_Assemble
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Theorems.hex_eb.hex_a4.Thm_PI_SRW_measure_isomorphism_at_infinity
import Theorems.hex_c5.hex_b9.Thm_PI_SRW_splitRow_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SplitRow.SplitRow := PI.SRW.splitRow_of_iso PI.SRW.measure_isomorphism_at_infinity
