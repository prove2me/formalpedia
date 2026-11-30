-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.coe_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:42.308062+00:00
-- url     : https://prove2.me/submissions/a0c01cc2-f2e3-4c4c-978d-8d3435eb7988

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (s : Set E) (hconv hcomp hint) :
    ((ConvexBody.mk s hconv hcomp hint : ConvexBody E) : Set E) = s := rfl
end NRR.Geometry.ConvexBody
