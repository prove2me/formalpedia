-- Prove2me | solution 1 for GlobalTheory.ModNBasis.primeToSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:05.288803+00:00
-- url     : https://prove2.me/submissions/2197fab1-e91f-4fa7-b278-bba80f26cf51

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ModNBasis
variable {O : Type*} [CommRing O] [IsDedekindDomain O]
namespace GlobalTheory.ModNBasis
theorem _root_.solution {n : O} (hn : ¬ IsUnit n) : primeToSub n ≤ nonZeroDivisors O := by
  intro s hs
  apply mem_nonZeroDivisors_of_ne_zero
  rintro rfl
  exact hn (isCoprime_zero_left.mp hs)
end GlobalTheory.ModNBasis
