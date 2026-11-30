-- Prove2me | Theorems.hex_2b.hex_a0.Thm_SubdetDiameter_Gauss_extreme_sub_linIndep
-- name    : SubdetDiameter.Gauss.extreme_sub_linIndep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.785755+00:00
-- url     : https://prove2.me/theorems/2ba0837f-dd9e-57e0-82ff-6211c6121b8c
-- title:
--   Three distinct extreme points are affinely independent
-- statement:
--   Let $S$ be a subset of a real vector space and let $u,v,w$ be three pairwise distinct extreme points of $S$. Then the vectors $u-v$ and $u-w$ are linearly independent.
--
--   Otherwise the three points would be collinear and the middle one would lie in the open segment between the other two. In the volume-expansion argument this shows that objectives maximized by three vertices lie in a subspace of codimension two.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 5 (dockable surface consumed by neighbours; lower-dimensional faces)

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem extreme_sub_linIndep {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (u v w : E)
    (hu : u ∈ Set.extremePoints ℝ S) (hv : v ∈ Set.extremePoints ℝ S)
    (hw : w ∈ Set.extremePoints ℝ S) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    LinearIndependent ℝ ![u - v, u - w] := by sorry

end SubdetDiameter.Gauss
