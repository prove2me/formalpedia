-- Prove2me | solution 1 for SphereOddDegree.SphereSuspensionTower.orientation_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:20:21.329847+00:00
-- url     : https://prove2.me/submissions/81059143-e9de-4009-ae9f-09aeafd30c6d

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace SphereSuspensionTower
theorem _root_.solution (T : SphereSuspensionTower)
    (n : ℕ) (hn : 1 ≤ n) : T.orientation.iso n hn = T.iso n hn := rfl
end SphereSuspensionTower
end SphereOddDegree
