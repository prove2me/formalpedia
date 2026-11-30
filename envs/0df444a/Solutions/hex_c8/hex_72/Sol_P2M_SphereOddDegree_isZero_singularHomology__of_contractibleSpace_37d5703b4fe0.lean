-- Prove2me | solution 1 for P2M_SphereOddDegree_isZero_singularHomology__of_contractibleSpace_37d5703b4fe0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:59.517722+00:00
-- url     : https://prove2.me/submissions/d717293c-e07d-4214-852a-2937578f259f

import Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k)
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero ((singularHomologyℤ k).obj (TopCat.of X)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  apply IsZero.of_iso _ (singularHomologyℤ_isoOfHomotopyEquivSpace k e)
  exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by omega)
end SphereOddDegree
