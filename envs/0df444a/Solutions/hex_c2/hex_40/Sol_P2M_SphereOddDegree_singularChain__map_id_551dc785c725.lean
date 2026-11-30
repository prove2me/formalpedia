-- Prove2me | solution 1 for P2M_SphereOddDegree_singularChain__map_id_551dc785c725
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:33:45.324292+00:00
-- url     : https://prove2.me/submissions/cc67786a-51fd-4d8c-8c59-3444c33c175c

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) :
    singularChainℤ.map (𝟙 X) = 𝟙 _ :=
  singularChainℤ.map_id X
end SphereOddDegree
