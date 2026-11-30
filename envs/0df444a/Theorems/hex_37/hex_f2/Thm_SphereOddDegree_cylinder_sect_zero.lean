-- Prove2me | Theorems.hex_37.hex_f2.Thm_SphereOddDegree_cylinder_sect_zero
-- name    : SphereOddDegree.cylinder_sect_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:56:23.597369+00:00
-- url     : https://prove2.me/theorems/37f22074-27f1-4e15-adf5-05e6557ae90f
-- title:
--   Sphere Odd Degree: cylinder sect zero
-- statement:
--   **Endpoint identity (start).** The singular cylinder restricts to `Sing f`
--   along the start inclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L199-L205
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L199-L205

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

theorem SphereOddDegree.cylinder_sect_zero {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 0 ≫ cylinder H = TopCat.toSSet.map f := by sorry
