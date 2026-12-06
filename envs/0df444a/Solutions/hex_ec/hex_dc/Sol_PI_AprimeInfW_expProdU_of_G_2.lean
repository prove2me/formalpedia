-- Prove2me | solution 2 for PI.AprimeInfW.expProdU_of_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:15.344978+00:00
-- url     : https://prove2.me/submissions/e2636781-367f-467c-a571-37dec8f0c051

import Mathlib
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Theorems.hex_e4.hex_28.Thm_PI_AprimeInfW_cayProdU_of_G
import Theorems.hex_54.hex_5b.Thm_PI_AprimeInfW_expProdU_of_cayProdU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (h : CayDensG) : ExpProdU := expProdU_of_cayProdU (cayProdU_of_G h)
end PI.AprimeInfW
