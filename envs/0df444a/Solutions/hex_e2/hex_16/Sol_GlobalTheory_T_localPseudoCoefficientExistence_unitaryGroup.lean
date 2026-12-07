-- Prove2me | solution 1 for GlobalTheory.T.localPseudoCoefficientExistence_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:28:58.8571+00:00
-- url     : https://prove2.me/submissions/fc67fd82-5b6a-460c-9100-60be086fc59a

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPseudoCoefficientExistenceUnitaryGroup
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_5b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPseudoCoefficientExistenceUnitaryGroupStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4a.hex_30.Thm_GlobalTheory_PsCo_Pc_localPC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.Pc1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.PsCo.Pc.LocalPC := by
  first | exact @GlobalTheory.PsCo.Pc.localPC_holds | exact GlobalTheory.PsCo.Pc.localPC_holds | (intros; apply GlobalTheory.PsCo.Pc.localPC_holds <;> assumption)
end _root_.GlobalTheory.T
