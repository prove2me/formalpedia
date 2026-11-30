-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.cutAreaLower_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:14.30913+00:00
-- url     : https://prove2.me/submissions/83fdbc24-9738-41e5-a55f-b61ba225303c

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea

set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    0 ≤ cutAreaLower K u c :=
  ENNReal.toReal_nonneg
end NRR.Geometry.ConvexBody
