-- Prove2me | solution 1 for Formalism.L2.Th1.F.sgStarBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T05:03:19.156805+00:00
-- url     : https://prove2.me/submissions/57febe1b-5bf8-49ad-950a-8448b1cc1d0f

import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_ab.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_OperatorUComm
import Definitions.hex_d9.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SgStar
import Definitions.hex_9e.hex_c7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HermHalfRight
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Theorems.hex_27.hex_f4.Thm_Formalism_L2_Th1_F_sigmaTaylorLow
import Theorems.hex_40.hex_42.Thm_Formalism_L2_Th1_F_sgStarBasic_of
import Theorems.hex_4a.hex_d4.Thm_Formalism_L2_Th1_F_sigmaEntire
import Theorems.hex_f8.hex_2f.Thm_Formalism_L2_Th1_F_sigmaOdd
import Theorems.hex_4c.hex_33.Thm_Formalism_L2_Th1_F_sigmaSimple
import Theorems.hex_c8.hex_af.Thm_Formalism_L2_Th1_F_sigmaZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : SgStarBasic :=
  sgStarBasic_of sigmaEntire sigmaOdd sigmaZero sigmaSimple sigmaTaylorLow
end Formalism.L2.Th1.F
