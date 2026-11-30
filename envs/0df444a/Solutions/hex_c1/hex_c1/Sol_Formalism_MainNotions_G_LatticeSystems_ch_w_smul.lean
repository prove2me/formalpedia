-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ch_w_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:08.077054+00:00
-- url     : https://prove2.me/submissions/e3256d79-00ac-4401-b911-4cbe0849c748

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) {X : Type*} [AddCommGroup X] [Module G.Kf X] [Module G.O X]
    [IsScalarTower G.O G.Kf X] (t : ℕ) (x : X) :
    G.P.w ^ t • x = (algebraMap G.O G.Kf G.P.w ^ (t : ℤ)) • x := by
  rw [zpow_natCast, ← map_pow, algebraMap_smul]
end Formalism.MainNotions.G.LatticeSystems
