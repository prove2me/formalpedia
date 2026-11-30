-- Prove2me | solution 1 for P2M_SphereOddDegree_homology__cupHomologyRight_16cdd5418485
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:09:41.255623+00:00
-- url     : https://prove2.me/submissions/bed53513-9599-4ce4-a1a9-cb028df3c9ee

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cochainCxZMod2 X).homologyπ q ≫ cupHomologyRight X p q φ hφ = cupRightMor' X p q φ hφ :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev q) q rfl).fac
    (CokernelCofork.ofπ (cupRightMor' X p q φ hφ) (cupRightMor'_toCycles X p q φ hφ))
    WalkingParallelPair.one
end SphereOddDegree
