-- Prove2me | solution 1 for SphereOddDegree.lift_const_comp_iso_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:55:32.300412+00:00
-- url     : https://prove2.me/submissions/a2d1d322-eaf9-4418-a85e-74234edc6c07

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (j : unitInterval) :
    Limits.prod.lift (𝟙 (TopCat.toSSet.obj X)) (TopCat.toSSet.map (constI X j)) ≫
        (PreservesLimitPair.iso TopCat.toSSet X unitI).inv
      = TopCat.toSSet.map (Limits.prod.lift (𝟙 X) (constI X j)) := by
  rw [Iso.comp_inv_eq, PreservesLimitPair.iso_hom]
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, ← Functor.map_comp,
      Limits.prod.lift_fst, CategoryTheory.Functor.map_id]
  · simp only [Category.assoc, prodComparison_snd, ← Functor.map_comp,
      Limits.prod.lift_snd]
end SphereOddDegree
