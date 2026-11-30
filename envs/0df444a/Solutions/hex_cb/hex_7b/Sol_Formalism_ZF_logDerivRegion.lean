-- Prove2me | solution 1 for Formalism.ZF.logDerivRegion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T05:06:24.394813+00:00
-- url     : https://prove2.me/submissions/3c475830-4c02-4d50-bd26-0578fe5f9b78

import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
import Definitions.hex_f6.hex_27.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_SmallHeightLogDeriv
import Definitions.hex_9e.hex_23.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRegionOf
import Definitions.hex_87.hex_96.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_Perron
import Definitions.hex_3d.hex_83.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_RectDoublePole
import Definitions.hex_90.hex_de.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LaurentAtOne
import Definitions.hex_ca.hex_52.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_RectShiftOf
import Definitions.hex_90.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_GzPNTOf
import Definitions.hex_46.hex_59.Def_Formalism_ZeroFreeRegion_LogDerivRegion
import Theorems.hex_e9.hex_69.Thm_Formalism_ZF_growthBound
import Theorems.hex_28.hex_6f.Thm_Formalism_ZF_landauLocal
import Theorems.hex_df.hex_f0.Thm_Formalism_ZF_logDerivBoundInRegionOfBounds
import Theorems.hex_8d.hex_39.Thm_Formalism_ZF_logDerivBoundRightHalfPlane
import Theorems.hex_cc.hex_33.Thm_Formalism_ZF_logDerivBoundedHeight
import Theorems.hex_54.hex_5c.Thm_Formalism_ZF_zeroFreeRegion
import Theorems.hex_03.hex_3f.Thm_Formalism_ZF_zetaInvBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZF
namespace Formalism.ZF
theorem _root_.solution : LogDerivRegion :=
  logDerivBoundInRegionOfBounds zeroFreeRegion logDerivBoundRightHalfPlane growthBound zetaInvBound_statement
    logDerivBoundedHeight landauLocal
end Formalism.ZF
