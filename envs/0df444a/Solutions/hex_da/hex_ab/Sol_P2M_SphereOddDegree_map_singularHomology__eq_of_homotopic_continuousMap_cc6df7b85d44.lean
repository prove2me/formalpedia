-- Prove2me | solution 1 for P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:43.370504+00:00
-- url     : https://prove2.me/submissions/f3563011-646d-423d-9bd4-8a0c003f0994

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator
import Theorems.hex_59.hex_e7.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic_continuousMap


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {X Y : TopCat.{0}} {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f)
      = (singularHomologyℤ n).map (TopCat.ofHom g) :=
  singularHomologyMap_eq_of_homotopic_continuousMap singularPrismOperator h n
end SphereOddDegree
