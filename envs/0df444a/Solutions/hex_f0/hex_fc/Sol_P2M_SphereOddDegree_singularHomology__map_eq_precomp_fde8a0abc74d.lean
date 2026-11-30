-- Prove2me | solution 1 for P2M_SphereOddDegree_singularHomology__map_eq_precomp_fde8a0abc74d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:53.327789+00:00
-- url     : https://prove2.me/submissions/29d924b9-a1a1-4c5c-9690-36bcaec5a38d

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Theorems.hex_db.hex_f0.Thm_SphereOddDegree_singularHomologyMap_eq_of_singularChainHomotopy


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (h : X ⟶ Y) {f g : Y ⟶ Z}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map (h ≫ f) = (singularHomologyℤ n).map (h ≫ g) :=
  singularHomologyMap_eq_of_singularChainHomotopy (singularChainHomotopy_precomp h H) n
end SphereOddDegree
