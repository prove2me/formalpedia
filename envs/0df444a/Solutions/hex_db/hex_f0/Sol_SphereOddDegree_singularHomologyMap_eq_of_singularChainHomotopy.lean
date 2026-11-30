-- Prove2me | solution 1 for SphereOddDegree.singularHomologyMap_eq_of_singularChainHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:52:17.022864+00:00
-- url     : https://prove2.me/submissions/0f12dedb-be9b-47bf-ba5c-8d3b6cc153ec

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  dsimp [singularHomologyℤ, singularHomologyFunctor, HomologicalComplex.homologyFunctor]
  exact H.homologyMap_eq n
end SphereOddDegree
