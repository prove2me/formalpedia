-- Prove2me | solution 1 for SphereOddDegree.cylinder_sect_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:34.793471+00:00
-- url     : https://prove2.me/submissions/d1386bed-9146-4e97-8c2f-17be242788fe

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Theorems.hex_1a.hex_48.Thm_SphereOddDegree_homotopyMap_one
import Theorems.hex_93.hex_07.Thm_SphereOddDegree_edge_vtx_one
import Theorems.hex_f4.hex_fa.Thm_SphereOddDegree_lift_const_comp_iso_inv

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 1 ≫ cylinder H = TopCat.toSSet.map g := by
  unfold sect cylinder; simp +decide [ ← Category.assoc ] ;
  convert congr_arg ( fun x => x ≫ TopCat.toSSet.map ( homotopyMap H ) ) ( lift_const_comp_iso_inv X 1 ) using 1;
  · rw [ edge_vtx_one ];
  · rw [ ← Functor.map_comp, homotopyMap_one ]
end SphereOddDegree
