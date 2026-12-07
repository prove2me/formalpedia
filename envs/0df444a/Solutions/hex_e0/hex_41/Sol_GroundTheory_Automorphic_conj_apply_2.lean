-- Prove2me | solution 2 for GroundTheory.Automorphic.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:38.850571+00:00
-- url     : https://prove2.me/submissions/620bfe9b-f2ad-46d0-80f2-0b9ed3e54ba0

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E]
variable {F E}
variable [Algebra.IsQuadraticExtension F E]
theorem solution (x : E) : conj F E x = algebraMap F E (Algebra.trace F E x) - x := by 
  rfl
