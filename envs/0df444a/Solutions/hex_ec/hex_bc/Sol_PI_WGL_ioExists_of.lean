-- Prove2me | solution 1 for PI.WGL.ioExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:24.002818+00:00
-- url     : https://prove2.me/submissions/dfc1abd8-64db-4a4a-bd0c-7654396a002a

import Definitions.hex_61.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ZScalarVanish
import Definitions.hex_48.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_IoXiHw
import Definitions.hex_01.hex_dd.Def_Formalism_PeriodIntegrals_HwIrred
import Definitions.hex_b6.hex_6a.Def_Formalism_PeriodIntegrals_GTBranch
import Definitions.hex_7c.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionIo
import Theorems.hex_6b.hex_7e.Thm_P2M_PI_WGL_ioExists_of__3083dde9c611


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions MvPolynomial
namespace PI.WGL
theorem _root_.solution (h3 : PI.HwIrred) (h4 : PI.GTBranch) (hx : XiFacts) : IoExists :=
  ioExists_of' h3 h4 hx
end PI.WGL
