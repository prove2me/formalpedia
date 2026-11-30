-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_boundary_local_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:09.69828+00:00
-- url     : https://prove2.me/submissions/0f8355bc-d4a2-49a8-93bf-e152e93a2e18

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Theorems.hex_f2.hex_81.Thm_Formalism_MainNotions_DIV_Inh_locBHyp_of_LocB
import Theorems.hex_fc.hex_30.Thm_Formalism_MainNotions_DIV_Inh_nonempty_boundary_local_trivial_biext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) {r j p : ℕ} (L : ModuliIntegralCharts.Loc D r j p) :
    Nonempty (BoundaryLocalData.LocB D L) ↔ LocBHyp D L :=
  ⟨fun ⟨B⟩ => locBHyp_of_LocB B, nonempty_boundary_local_trivial_biext D L⟩
end Formalism.MainNotions.DIV.Inh
