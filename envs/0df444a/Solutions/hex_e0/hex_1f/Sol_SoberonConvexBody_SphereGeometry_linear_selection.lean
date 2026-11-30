-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.linear_selection
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:29:14.777123+00:00
-- url     : https://prove2.me/submissions/fb2702e9-dece-46cd-bef7-452239cc37ab

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem _root_.solution (I : Finset (Fin 4)) (k : Fin 4) :
    (∑ s : SignQuad, cubeCharacter I s * signFactor (quadPattern s k)) =
      if I = {k} then (16 : Real) else 0  := by
  unfold cubeCharacter signFactor quadPattern
  fin_cases k <;> fin_cases I <;> simp (decide := true) [Fintype.sum_prod_type] <;> norm_num

