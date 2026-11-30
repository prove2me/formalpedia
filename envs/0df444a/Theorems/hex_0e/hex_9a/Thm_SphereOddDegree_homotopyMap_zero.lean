-- Prove2me | Theorems.hex_0e.hex_9a.Thm_SphereOddDegree_homotopyMap_zero
-- name    : SphereOddDegree.homotopyMap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:21.189359+00:00
-- url     : https://prove2.me/theorems/0e9a1598-4d06-495a-9a99-27598c0485f5
-- title:
--   Sphere Odd Degree: homotopy Map zero
-- statement:
--   At interval coordinate `0`, the repackaged homotopy recovers `f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L79-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L79-L103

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

theorem SphereOddDegree.homotopyMap_zero {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    Limits.prod.lift (𝟙 X) (constI X 0) ≫ homotopyMap H = f := by sorry
