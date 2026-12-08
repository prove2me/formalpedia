-- Prove2me | solution 3 for FunctorialResolution.Blowup.affineBlowup_eq_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:21.717658+00:00
-- url     : https://prove2.me/submissions/eccc2470-6274-43cf-8b2c-45752ef1d431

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold affineBlowup; try unfold AlgebraicGeometry.Proj; try unfold reesGrading; first | rfl | ring | abel | norm_num | simp_all | grind)
