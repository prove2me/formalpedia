-- Prove2me | solution 2 for Formalism.MainNotions.flipOneThree.Pf.detY_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:50.603581+00:00
-- url     : https://prove2.me/submissions/e1e9c0a1-a8ef-4f7c-aa17-5d1833d67c17

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)
theorem solution : detY A r = (genY A r).det := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
