-- Prove2me | solution 1 for PI.VolStabS.densAA_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:31:41.006025+00:00
-- url     : https://prove2.me/submissions/f42165ca-06ba-47ea-b8ca-e96e25029b6c

import Mathlib
import Definitions.hex_09.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHIL
import Definitions.hex_1d.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHF
import Definitions.hex_c8.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFAll
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
import Definitions.hex_69.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensVol
import Definitions.hex_64.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHTop
import Theorems.hex_59.hex_51.Thm_PI_VolStabS_densAA_of
import Theorems.hex_cf.hex_d5.Thm_PI_VolStabS_fFCount_holds
import Theorems.hex_98.hex_2d.Thm_PI_VolStabS_fibLat_holds
import Theorems.hex_72.hex_a7.Thm_PI_VolStabS_idxAA_of
import Theorems.hex_d1.hex_da.Thm_PI_VolStabS_idxL_holds
import Theorems.hex_02.hex_21.Thm_PI_VolStabS_latFacts_holds
import Theorems.hex_30.hex_eb.Thm_PI_VolStabS_resAA_of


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
theorem _root_.solution (hV : VolAA) (hH : HensAA) (hI : IdxH) (hC : CntAA) : DensAA :=
  densAA_of fibLat_holds fFCount_holds
    (resAA_of hV latFacts_holds hH (idxAA_of idxL_holds hI) hC)
end PI.VolStabS
