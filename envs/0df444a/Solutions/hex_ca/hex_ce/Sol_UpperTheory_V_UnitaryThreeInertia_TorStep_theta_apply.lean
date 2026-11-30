-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.theta_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:30.093606+00:00
-- url     : https://prove2.me/submissions/a844edd9-08b6-4ed4-83d0-39e174fb6176

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_4d.hex_5f.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_J_conj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution (z : GL (Fin 3) R) (a b : Fin 3) :
    (theta z : Matrix (Fin 3) (Fin 3) R) a b = ((z⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) b.rev a.rev := by
  rw [theta_val, J_conj_apply]
end UpperTheory.V.UnitaryThreeInertia.TorStep
