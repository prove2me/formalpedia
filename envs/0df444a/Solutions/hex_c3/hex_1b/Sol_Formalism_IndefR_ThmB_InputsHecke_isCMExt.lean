-- Prove2me | solution 1 for Formalism.IndefR.ThmB.InputsHecke.isCMExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:11.454794+00:00
-- url     : https://prove2.me/submissions/5d1eccdd-3091-4660-845b-404ea87671c7

import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_06.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.ThmB Formalism.IndefR.ThmB.InputsHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.ThmB.InputsHecke
theorem _root_.solution (D : D7) : HeckeCharacterZeroLocus.ThmBIn.IsCMExt D.host.F D.host.E D.sp.cm.sig :=
  ⟨D.sp.cm.totReal, D.sp.cm.cmUnram.1, D.sp.cm.deg2, fun τ x => D.sp.cm.cmUnram.2.1 τ x⟩
end Formalism.IndefR.ThmB.InputsHecke
