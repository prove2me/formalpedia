-- Prove2me | solution 1 for SphereOddDegree.projMonodromyHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:14.127131+00:00
-- url     : https://prove2.me/submissions/6b3a70e9-d418-4d64-916c-1bb5282fe70e

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) :
    projMonodromyHom n x a = projMonodromyPerm n (FundamentalGroup.toPath a) := rfl
end SphereOddDegree
