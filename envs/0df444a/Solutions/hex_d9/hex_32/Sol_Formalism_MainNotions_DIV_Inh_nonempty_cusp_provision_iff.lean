-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_cusp_provision_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:17.759343+00:00
-- url     : https://prove2.me/submissions/3a99669f-7ffa-44ac-95c2-d288b86737e6

import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Theorems.hex_ac.hex_93.Thm_Formalism_MainNotions_DIV_Inh_nonempty_cusp_provision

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
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) : Nonempty (Formalism.MainNotions.WeightFamilies.Prov D) ↔ OsRingOfIntegers D :=
  ⟨fun ⟨p⟩ => ⟨p.KO, p.fKO, p.nfKO, ⟨p.eO⟩⟩, nonempty_cusp_provision D⟩
end Formalism.MainNotions.DIV.Inh
