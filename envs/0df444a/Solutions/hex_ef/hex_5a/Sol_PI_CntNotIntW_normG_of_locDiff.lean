-- Prove2me | solution 1 for PI.CntNotIntW.normG_of_locDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:16:00.969963+00:00
-- url     : https://prove2.me/submissions/f0957d53-f442-421c-a6c9-b081cdbd661f

import Mathlib
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
import Definitions.hex_c0.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NormGOfLocDiff
import Theorems.hex_e6.hex_64.Thm_PI_CntNotIntW_normG_of_loc
import Theorems.hex_42.hex_53.Thm_PI_CntNotIntW_different_lattice_index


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
theorem _root_.solution (hL : LocDiff) : NormG := normG_of_loc hL different_lattice_index
end PI.CntNotIntW
