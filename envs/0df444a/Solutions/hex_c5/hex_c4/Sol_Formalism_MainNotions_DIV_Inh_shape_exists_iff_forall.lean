-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.shape_exists_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:06.669274+00:00
-- url     : https://prove2.me/submissions/33d3dfc5-baed-4e12-8609-73a12eb1a52e

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Theorems.hex_af.hex_50.Thm_Formalism_MainNotions_DIV_Inh_shape_congr
import Theorems.hex_e0.hex_e0.Thm_Formalism_MainNotions_DIV_Inh_nonempty_entries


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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D} {X : Inst D L}
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution : (∃ E : Ent D, Shape D L X E) ↔ ∀ E : Ent D, Shape D L X E := ⟨fun ⟨E, h⟩ E' => shape_congr h E', fun h => (nonempty_entries D).elim fun E => ⟨E, h E⟩⟩
end Formalism.MainNotions.DIV.Inh
