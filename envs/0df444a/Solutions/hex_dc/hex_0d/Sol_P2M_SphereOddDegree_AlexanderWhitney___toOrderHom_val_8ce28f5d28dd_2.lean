-- Prove2me | solution 2 for P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:26:38.47237+00:00
-- url     : https://prove2.me/submissions/210091c1-0bc7-4f64-8489-3fc3187cf20c

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Theorems.hex_67.hex_cc.Thm_P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution {n : ℕ} (k : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom x : ℕ) = if x.val < k.val then x.val else x.val + 1 := by
  show (k.succAbove x : ℕ) = _; rw [succAbove_val']
end SphereOddDegree.AlexanderWhitney
