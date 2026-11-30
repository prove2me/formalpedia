-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_extO_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:28.999367+00:00
-- url     : https://prove2.me/submissions/4b2a5350-63b4-4484-a330-84e258140b0c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    IsLattice G.O (extO G.O (G.P.ι v) (G.P.σ v) s Lv) := by
  obtain ⟨g, hg, rfl⟩ := hLv
  exact ⟨_, la_tw_det (G.P.ι v) (G.P.σ v) s g hg, la_extO_G G v s g⟩
end Formalism.MainNotions.G.LatticeSystems
