-- Prove2me | solution 1 for GlobalTheory.CMNorm.unit_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:56:43.706293+00:00
-- url     : https://prove2.me/submissions/14d4fde6-ad27-42bf-8e15-18f090aca1fd

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
namespace GlobalTheory.CMNorm
theorem _root_.solution (x : Unit → R) : x = x () • (1 : Unit → R) := by
  funext u; cases u; simp
end GlobalTheory.CMNorm
