-- Prove2me | solution 1 for Formalism.FG.HeightVAux.map_atYv
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:41:55.354291+00:00
-- url     : https://prove2.me/submissions/d2ac123f-5397-4f92-ac63-2622bd096f85

import Definitions.hex_3c.hex_07.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FunctionalEquationHomVector
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_32.hex_31.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftFE
import Definitions.hex_92.hex_9a.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FrobSqV
import Definitions.hex_58.hex_e7.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_CongrV
import Definitions.hex_65.hex_ad.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_HeightV
import Theorems.hex_5b.hex_8d.Thm_Formalism_FG_HeightVAux_hasSubst_vY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FG Formalism.FG.HeightVAux
open MvPowerSeries Formalism.G Formalism.LT
variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [DecidableEq ι] {τ : Type*}
namespace Formalism.FG.HeightVAux
theorem _root_.solution {S : Type*} [CommRing S] (φ : R →+* S) (g : MvPowerSeries ι R) :
    map φ (atYv g) = atYv (map φ g) := by
  unfold atYv
  rw [map_subst hasSubst_vY]
  congr 1
  funext i
  exact map_X φ _
end Formalism.FG.HeightVAux
