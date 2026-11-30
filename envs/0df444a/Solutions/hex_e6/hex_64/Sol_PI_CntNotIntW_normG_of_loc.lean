-- Prove2me | solution 1 for PI.CntNotIntW.normG_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:51.484132+00:00
-- url     : https://prove2.me/submissions/7dd14ccc-00a8-4c8b-a3db-4bd7dd489870

import Mathlib
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Definitions.hex_c0.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NormGOfLocDiff
import Theorems.hex_18.hex_a6.Thm_PI_CntNotIntW_congruence_subgroup_index
import Theorems.hex_8f.hex_ea.Thm_PI_CntNotIntW_frIntG_of
import Theorems.hex_12.hex_d7.Thm_PI_CntNotIntW_normG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.CntNotIntW
namespace PI.CntNotIntW
theorem _root_.solution (hL : LocDiff) (hD : DiffG) : NormG := normG_of (frIntG_of hL hD) congruence_subgroup_index
end PI.CntNotIntW
