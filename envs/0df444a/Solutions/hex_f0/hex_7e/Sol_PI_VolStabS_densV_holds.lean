-- Prove2me | solution 1 for PI.VolStabS.densV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:13:52.623922+00:00
-- url     : https://prove2.me/submissions/bfa85b5c-4772-466f-9306-33ec748459d7

import Mathlib
import Definitions.hex_88.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVTop
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_b4.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSec
import Definitions.hex_ed.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExistsUnifFv
import Definitions.hex_02.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVAll
import Theorems.hex_ac.hex_5c.Thm_PI_VolStabS_densV_of_gram
import Theorems.hex_fb.hex_fc.Thm_PI_VolStabS_dxOpen_of
import Theorems.hex_7c.hex_de.Thm_PI_VolStabS_gramFilt_of
import Theorems.hex_88.hex_2b.Thm_PI_VolStabS_secGram_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution : DensV :=
  densV_of_gram (gramFilt_of (dxOpen_of secGram_holds))
end PI.VolStabS
