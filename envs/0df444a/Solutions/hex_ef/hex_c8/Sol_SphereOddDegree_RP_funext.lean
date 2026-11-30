-- Prove2me | solution 1 for SphereOddDegree.RP.funext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:45:57.683269+00:00
-- url     : https://prove2.me/submissions/f247a5aa-c50e-4a17-bfbb-e4de05f135ff

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_e1.hex_b0.Thm_SphereOddDegree_RP_ind

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace RP
theorem _root_.solution {n : ℕ} {β : Sort*} {f g : RP n → β}
    (h : ∀ x : Sphere n, f (proj n x) = g (proj n x)) : f = g :=
  _root_.funext (RP.ind h)
end RP
end SphereOddDegree
