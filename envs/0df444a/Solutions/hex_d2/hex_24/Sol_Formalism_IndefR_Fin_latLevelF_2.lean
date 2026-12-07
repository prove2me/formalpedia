-- Prove2me | solution 2 for Formalism.IndefR.Fin.latLevelF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:17.470573+00:00
-- url     : https://prove2.me/submissions/e6c7e200-e978-414a-8b06-be07bbc6ecdf

import Definitions.hex_de.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceAt
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Theorems.hex_9f.hex_68.Thm_Formalism_IndefR_Fin_latLevel_of
import Theorems.hex_8b.hex_8a.Thm_Formalism_IndefR_Fin_latSelfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Fin
theorem _root_.solution (D : Formalism.BasicNotions.D7) : LatLevel D := latLevel_of (latSelfDual D)
end Formalism.IndefR.Fin
