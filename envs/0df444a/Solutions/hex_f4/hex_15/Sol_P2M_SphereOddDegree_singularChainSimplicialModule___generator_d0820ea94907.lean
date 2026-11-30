-- Prove2me | solution 1 for P2M_SphereOddDegree_singularChainSimplicialModule___generator_d0820ea94907
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:12:19.641125+00:00
-- url     : https://prove2.me/submissions/5b4a4a3f-8589-464a-983b-8c86e6afe468

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_ca.hex_16.Thm_SphereOddDegree_singularChainSimplicialModule_map_generator

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R] (Z : TopCat.{0})
    (n : ℕ) (i : Fin (n + 2)) (σ : singularSimplices Z (n + 1)) :
    ((singularChainSimplicialModule R Z).δ i).hom
      ((Limits.Sigma.ι (fun (_ : singularSimplices Z (n + 1)) => ModuleCat.of R R) σ).hom (1 : R))
    = (Limits.Sigma.ι (fun (_ : singularSimplices Z n) => ModuleCat.of R R)
        (faceSimplex Z n i σ)).hom (1 : R) :=
  singularChainSimplicialModule_map_generator R Z n (n + 1) (SimplexCategory.δ i).op σ
end SphereOddDegree
