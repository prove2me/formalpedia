-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.J2of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:40:33.952502+00:00
-- url     : https://prove2.me/submissions/53371f1c-f1ee-403c-9682-cb7b6406242f

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (ν : X.B.I.Ginf → Measure X.B.I.Ginf) (γ : PN.Pts D.host.E D.R.rS) : 0 ≤ J2of Y u u' ν γ := by
  unfold J2of
  split_ifs
  · positivity
  · exact le_refl 0
end Formalism.L2.SG.NGAnalytic
