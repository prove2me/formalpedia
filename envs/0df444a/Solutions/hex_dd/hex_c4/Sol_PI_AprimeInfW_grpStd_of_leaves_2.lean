-- Prove2me | solution 2 for PI.AprimeInfW.grpStd_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:09:42.339169+00:00
-- url     : https://prove2.me/submissions/0611326a-d24b-48fa-a6d8-c56b617df163

import Mathlib
import Definitions.hex_cb.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEx
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_d9.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UniInf
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Theorems.hex_be.hex_17.Thm_PI_AprimeInfW_grpDens_of_exp
import Theorems.hex_2c.hex_27.Thm_P2M_PI_AprimeInfW_chiStab__9838d471f534
import Theorems.hex_46.hex_9a.Thm_PI_AprimeInfW_blockEx_holds
import Theorems.hex_46.hex_21.Thm_PI_AprimeInfW_grpInj_holds
import Theorems.hex_ec.hex_91.Thm_PI_AprimeInfW_grpPiecesStd_of
import Theorems.hex_f8.hex_43.Thm_PI_AprimeInfW_grpStd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (hE : ExpProdU) (hH : GrpHaarH) : GrpStd :=
  grpStd_of (grpPiecesStd_of blockEx_holds chiStab' (grpDens_of_exp hE) hH grpInj_holds)
end PI.AprimeInfW
