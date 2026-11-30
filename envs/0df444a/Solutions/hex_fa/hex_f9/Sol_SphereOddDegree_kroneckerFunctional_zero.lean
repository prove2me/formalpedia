-- Prove2me | solution 1 for SphereOddDegree.kroneckerFunctional_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:46:39.246134+00:00
-- url     : https://prove2.me/submissions/3cdd510a-5014-421c-8d73-0e5104af5042

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
import Theorems.hex_f4.hex_d9.Thm_SphereOddDegree_homology_hom_ext

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (n : ℕ)
    (h0 : cochainCoboundary (ZMod 2) X n (0 : singularCochainGroup (ZMod 2) X n) = 0) :
    kroneckerFunctional X n 0 h0 = 0 := by
  apply homology_hom_ext
  rw [kroneckerFunctional_homologyπ, comp_zero, comp_zero]
end SphereOddDegree
