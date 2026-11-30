-- Prove2me | solution 1 for SphereOddDegree.cupPowZMod2_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:31:38.544319+00:00
-- url     : https://prove2.me/submissions/6c8ad28a-b59a-4d2e-863a-fa6f96da1483

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct

set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (a : cohomologyZMod2 X 1) (n : ℕ) :
    cupPowZMod2 a (n + 1) = cupZMod2 (cupPowZMod2 a n) a := rfl
end SphereOddDegree
