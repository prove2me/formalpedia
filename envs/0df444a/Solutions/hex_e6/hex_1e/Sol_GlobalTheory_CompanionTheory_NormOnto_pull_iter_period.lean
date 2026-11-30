-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.pull_iter_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:28.513253+00:00
-- url     : https://prove2.me/submissions/e12c9e1f-f192-4dc2-9eed-e4a1d8a4cc27

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_CompanionTheory_NormOnto_mem_pull_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution (T : RingAut B) (ℓ : ℕ) (hT : T ^ ℓ = 1) (I : Ideal B) :
    (pull T)^[ℓ] I = I := by
  ext b
  rw [mem_pull_iter, hT]
  rfl
end GlobalTheory.CompanionTheory.NormOnto
