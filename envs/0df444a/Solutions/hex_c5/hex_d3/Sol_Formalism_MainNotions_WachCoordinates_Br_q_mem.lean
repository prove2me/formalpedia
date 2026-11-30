-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.q_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:37.509821+00:00
-- url     : https://prove2.me/submissions/396bd535-9874-4c79-9ccd-6e4948c94561

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_43.hex_da.Thm_Formalism_MainNotions_WachCoordinates_Br_p_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution : Bs.q ∈ PsM Bs := p_mem (Bs := Bs) 0
end Formalism.MainNotions.WachCoordinates.Br
