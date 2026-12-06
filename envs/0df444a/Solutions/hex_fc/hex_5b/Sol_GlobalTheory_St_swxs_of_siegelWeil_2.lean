-- Prove2me | solution 2 for GlobalTheory.St.swxs_of_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:43:52.59657+00:00
-- url     : https://prove2.me/submissions/c663c66a-41f0-4967-b1b7-f428fcde5f74

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_c1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilVolumes
import Definitions.hex_99.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SwxsOfSiegelWeil
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_St_siegelWeil_volumes
import Theorems.hex_f7.hex_ce.Thm_MassDataVolumesW_stepCM
import Theorems.hex_b1.hex_a5.Thm_MassDataVolumesW_stepHerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.St
namespace GlobalTheory.St
theorem _root_.solution :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → PI.VolStabS.MassDataS.SWXS :=
  fun h _ X => GlobalTheory.St.siegelWeil_volumes h _ _ _ (MassDataVolumesW.stepCM X) _ _ (MassDataVolumesW.stepHerm X)
end GlobalTheory.St
