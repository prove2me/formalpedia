-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights.LFTie.weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:41.097711+00:00
-- url     : https://prove2.me/submissions/f143c158-a82f-478b-9a4c-ca182aa2d3bf

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
namespace LFTie
theorem _root_.solution (h : LFTie) : LFTieWeil :=
  fun E _ _ _ H l Dw c n a ha e _ => h E H l Dw c n a ha (dTw Dw e)
end LFTie
end GlobalTheory.IndefiniteRowSideFullHecke.CoefficientSpaceWeights
