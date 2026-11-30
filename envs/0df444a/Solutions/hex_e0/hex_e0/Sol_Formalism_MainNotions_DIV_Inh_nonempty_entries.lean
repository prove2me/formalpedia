-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:26:37.891142+00:00
-- url     : https://prove2.me/submissions/dc6f04ef-3c2c-43d1-8501-bb94ebc61f86

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Theorems.hex_b0.hex_4a.Thm_Formalism_MainNotions_DIV_Inh_nonempty_entries_of_partition
import Theorems.hex_41.hex_c2.Thm_Formalism_MainNotions_DIV_Inh_nuIsPart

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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) : Nonempty (Ent D) := nonempty_entries_of_partition D (nuIsPart D)
end Formalism.MainNotions.DIV.Inh
