-- Prove2me | solution 1 for SphereOddDegree.RP.ind
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:13.969076+00:00
-- url     : https://prove2.me/submissions/fda4592f-3783-45b4-8fbe-8f3a2ffcaf12

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace RP
theorem _root_.solution {n : ℕ} {motive : RP n → Prop}
    (h : ∀ x : Sphere n, motive (proj n x)) (q : RP n) : motive q :=
  Quotient.inductionOn q h
end RP
end SphereOddDegree
