-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.essentialPacket_of_packet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:50.966186+00:00
-- url     : https://prove2.me/submissions/0c9cd9d8-d239-4fe9-92c7-2a5dddaf8f63

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
attribute [instance] LocB.xAdd LocB.xMod LocB.iRr LocB.iRd LocB.iRl LocB.iRn LocB.iRi LocB.iYa LocB.iYm
  LocB.iXa LocB.iXm LocB.iSg LocB.iSk LocB.iSm LocB.iSt LocB.fbAdd LocB.fbMod
variable (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D)
namespace Formalism.MainNotions.BoundaryLocalData
theorem _root_.solution {D : Formalism.BasicNotions.D7} {X : ModuliIntegralCharts.Prov D} {Y : Prov D X} {ka : ℝ} (h : Stmt D X Y ka) :
    BoundsOfCoreAdmissibleData D X Y ka :=
  fun a => ⟨(h a).1.2, (h a).2.1, (h a).2.2.1.2, (h a).2.2.2.1, (h a).2.2.2.2.1⟩
end Formalism.MainNotions.BoundaryLocalData
