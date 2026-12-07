-- Prove2me | solution 2 for FunctorialResolution.Blowup.exceptionalIdeal_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:55.897062+00:00
-- url     : https://prove2.me/submissions/8ee6a84e-1f49-438a-9869-9ee35e40929a

import Mathlib
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open FunctorialResolution FunctorialResolution.Blowup
noncomputable section
theorem solution {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    exceptionalIdeal f Z = Z.comap f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
