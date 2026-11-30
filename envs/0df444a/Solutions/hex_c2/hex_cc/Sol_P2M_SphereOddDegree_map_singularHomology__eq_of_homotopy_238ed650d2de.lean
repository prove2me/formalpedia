-- Prove2me | solution 1 for P2M_SphereOddDegree_map_singularHomology__eq_of_homotopy_238ed650d2de
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:32.524623+00:00
-- url     : https://prove2.me/submissions/53d8bd7f-8d2e-4ed7-93a1-71622a7b05b4

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator
import Theorems.hex_00.hex_df.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopy


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g :=
  singularHomologyMap_eq_of_homotopy singularPrismOperator H n
end SphereOddDegree
