-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.packet_of_essential_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:30:39.898143+00:00
-- url     : https://prove2.me/submissions/85d57f31-d2e4-472b-ba50-dc3f26c1e03b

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
theorem _root_.solution {D : Formalism.BasicNotions.D7} {X : ModuliIntegralCharts.Prov D} {Y : Prov D X} {ka : ℝ} (h : BoundsOfCoreAdmissibleData D X Y ka)
    (t : Comparison₂ D X Y ka) : Stmt D X Y ka :=
  fun a => ⟨⟨t.1, (h a).1⟩, (h a).2.1, ⟨t.2.1, (h a).2.2.1⟩, (h a).2.2.2.1, (h a).2.2.2.2, t.2.2⟩
end Formalism.MainNotions.BoundaryLocalData
