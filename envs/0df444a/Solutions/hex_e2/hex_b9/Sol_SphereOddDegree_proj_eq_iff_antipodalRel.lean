-- Prove2me | solution 1 for SphereOddDegree.proj_eq_iff_antipodalRel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:30.501069+00:00
-- url     : https://prove2.me/submissions/d10b532c-52c0-45d9-92ea-bd68a814a3ac

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {x y : Sphere n} :
    proj n x = proj n y ↔ AntipodalRel x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
end SphereOddDegree
