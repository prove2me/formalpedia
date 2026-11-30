-- Prove2me | solution 1 for GroundTheory.PAdicHodge.free_of_finite_of_noZeroSMulDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:50.046499+00:00
-- url     : https://prove2.me/submissions/57bc846a-91d4-4e69-8dec-078f7a17981d

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_45.hex_ee.Thm_GroundTheory_PAdicHodge_free_of_finite_of_isTorsionFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [Module.Finite R M] [NoZeroSMulDivisors R M] :
    Module.Free R M :=
  free_of_finite_of_isTorsionFree
end GroundTheory.PAdicHodge
