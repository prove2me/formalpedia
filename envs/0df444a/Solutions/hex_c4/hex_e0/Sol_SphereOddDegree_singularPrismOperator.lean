-- Prove2me | solution 1 for SphereOddDegree.singularPrismOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:14.313269+00:00
-- url     : https://prove2.me/submissions/a53d07c8-4500-451f-82d3-213f1a0d9a87

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution : SingularPrismOperator :=
  fun H => ⟨singularChainHomotopyOfHomotopy H⟩
end SphereOddDegree
