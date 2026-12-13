-- Prove2me | solution 2 for FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:18.866534+00:00
-- url     : https://prove2.me/submissions/efad4337-ea73-43b2-b6bd-86f84b7c6bf7

import Mathlib
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open FunctorialResolution FunctorialResolution.Blowup
variable {R : Type*} [CommRing R]
theorem solution (I : Ideal R) (r : R) :
    reesDegreeZeroEquiv I r = reesDegreeZeroRingHom I r := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold reesDegreeZeroEquiv; try unfold reesDegreeZeroRingHom; first | rfl | simp_all | ring | omega | grind | aesop)
