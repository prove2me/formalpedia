-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.teich_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:28:34.982542+00:00
-- url     : https://prove2.me/submissions/a636853d-51e7-41f2-90d5-51cb71f38c95

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_0e.hex_7d.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_teich_zero
import Theorems.hex_de.hex_3f.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_teich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG''
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG''
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (k : Fin 2) : Function.Injective (D.ntypes.teichC k) := by
  intro x y hxy
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · rw [hx, hy]
    · rw [hx, teich_zero] at hxy
      exact absurd hxy.symm (teich_ne_zero D k y hy)
  · by_cases hy : y = 0
    · rw [hy, teich_zero] at hxy
      exact absurd hxy (teich_ne_zero D k x hx)
    · exact D.ntypes.teichC_inj k x y hx hy hxy
end Formalism.MainNotions.N.PlaceLabelTeichmuller
