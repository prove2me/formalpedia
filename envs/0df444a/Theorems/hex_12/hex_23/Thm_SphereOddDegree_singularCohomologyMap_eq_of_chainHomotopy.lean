-- Prove2me | Theorems.hex_12.hex_23.Thm_SphereOddDegree_singularCohomologyMap_eq_of_chainHomotopy
-- name    : SphereOddDegree.singularCohomologyMap_eq_of_chainHomotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:59.084819+00:00
-- url     : https://prove2.me/theorems/1223a499-dcb1-4415-b44c-5c3f87f965aa
-- title:
--   Sphere Odd Degree: singular Cohomology Map eq of chain Homotopy
-- statement:
--   **Unconditional dualization step.** If the singular chain maps (with
--   coefficients in `M : ModuleCat R`) induced by two continuous maps `f, g : X ⟶ Y`
--   are chain-homotopic, then the induced pullbacks on the `n`-th singular cohomology
--   `Hⁿ(-; M)` are equal.
--
--   This is the genuine cohomology consumer of a chain homotopy: it requires no prism
--   operator.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L63-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L63-L71

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyMap_eq_of_chainHomotopy
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
                  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map g)) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by sorry
