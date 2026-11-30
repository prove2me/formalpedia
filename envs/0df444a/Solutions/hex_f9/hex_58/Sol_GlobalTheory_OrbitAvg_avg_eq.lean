-- Prove2me | solution 1 for GlobalTheory.OrbitAvg.avg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T19:32:38.987339+00:00
-- url     : https://prove2.me/submissions/a9e47134-afcf-4d42-9385-c327b43f4f8f

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjection
import Theorems.hex_78.hex_88.Thm_GlobalTheory_OrbitAvg_avgH_refine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OrbitAvg
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (π : G →* Module.End ℂ V) (L : Subgroup G)
namespace GlobalTheory.OrbitAvg
theorem _root_.solution {H : Subgroup L} {x : V} [H.FiniteIndex] (hH : H ≤ stab π L x) :
    avg π L x = avgH π L H x := (avgH_refine π L hH le_rfl).symm
end GlobalTheory.OrbitAvg
