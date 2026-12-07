-- Prove2me | solution 2 for FunctorialResolution.Blowup.affineBlowup_eq_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:51.964245+00:00
-- url     : https://prove2.me/submissions/a8b1ea95-04db-4730-a47c-278db6c425f6

import Mathlib
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.Blowup
universe u
variable {R : Type u} [CommRing R]
theorem solution (I : Ideal R) :
    affineBlowup I = AlgebraicGeometry.Proj (reesGrading I) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
