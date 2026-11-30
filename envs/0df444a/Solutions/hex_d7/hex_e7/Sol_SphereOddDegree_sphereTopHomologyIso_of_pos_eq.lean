-- Prove2me | solution 1 for SphereOddDegree.sphereTopHomologyIso_of_pos_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:20:43.598267+00:00
-- url     : https://prove2.me/submissions/0fce4671-eeda-4c8b-8878-822c3748b5b3

import Definitions.hex_ce.hex_95.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereSuspensionTowerFromMV
import Definitions.hex_53.hex_74.Def_NRR_OddSphereDegree_AlgebraicTopology_SphereOrientationPosFromMV

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    sphereTopHomologyIso_of_pos n hn =
      sphereTopHomologyIso_unconditional n hn := rfl
end SphereOddDegree
