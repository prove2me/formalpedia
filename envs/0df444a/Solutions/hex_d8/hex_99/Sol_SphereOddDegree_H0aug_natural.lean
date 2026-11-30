-- Prove2me | solution 1 for SphereOddDegree.H0aug_natural
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:03.598925+00:00
-- url     : https://prove2.me/submissions/024fe883-79b6-42ac-ac40-9f219974cb04

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected
import Theorems.hex_c1.hex_58.Thm_SphereOddDegree_aug_natural
import Theorems.hex_a9.hex_7c.Thm_SphereOddDegree_opcyclesMap_descOpcycles

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    (singularHomologyℤ 0).map f ≫ H0aug Z = H0aug Y := by
  have h_comm : (singularChainℤ.map f).f 0 ≫ aug Z = aug Y := aug_natural f
  have key : HomologicalComplex.homologyMap (singularChainℤ.map f) 0 ≫ H0aug Z = H0aug Y := by
    unfold H0aug
    have h_nat := HomologicalComplex.homologyι_naturality (singularChainℤ.map f) 0
    rw [← Category.assoc, h_nat, Category.assoc]
    have h_desc := opcyclesMap_descOpcycles (singularChainℤ.map f) (aug Z) (aug Y) prev_zero (aug_comp_boundary_eq_zero Z) (aug_comp_boundary_eq_zero Y) h_comm
    rw [h_desc]
  exact key
end SphereOddDegree
