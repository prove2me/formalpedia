-- Prove2me | solution 1 for P2M_SphereOddDegree_homology__classCycleRepr_f8e611a27bc4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:12:01.417131+00:00
-- url     : https://prove2.me/submissions/a248982c-954e-4619-864b-c800f32ce4fa

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    ((cochainCxZMod2 X).homologyπ n).hom (classCycleRepr X n a) = a :=
  Function.surjInv_eq
    ((ModuleCat.epi_iff_surjective ((cochainCxZMod2 X).homologyπ n)).1 inferInstance) a
end SphereOddDegree
