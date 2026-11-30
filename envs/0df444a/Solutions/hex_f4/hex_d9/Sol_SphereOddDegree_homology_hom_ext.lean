-- Prove2me | solution 1 for SphereOddDegree.homology_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:55.924737+00:00
-- url     : https://prove2.me/submissions/4739003e-c271-4f52-abae-a502ed0d4f0d

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} {n : ℕ} {Z : ModuleCat.{0} (ZMod 2)}
    {f g : homologyZMod2 X n ⟶ Z}
    (h : (chainCxZMod2 X).homologyπ n ≫ f = (chainCxZMod2 X).homologyπ n ≫ g) :
    f = g :=
  (cancel_epi ((chainCxZMod2 X).homologyπ n)).1 h
end SphereOddDegree
