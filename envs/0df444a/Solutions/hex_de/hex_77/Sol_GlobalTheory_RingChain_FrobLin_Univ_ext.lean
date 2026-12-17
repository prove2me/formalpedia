-- Prove2me | solution 1 for GlobalTheory.RingChain.FrobLin.Univ.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:26.336148+00:00
-- url     : https://prove2.me/submissions/0133bd25-e031-4f22-bb82-6a159e078a01

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
namespace GlobalTheory.RingChain.FrobLin
namespace Univ
theorem _root_.solution {σ : M →+ N} (h : Univ A p q σ) {g g' : N →ₗ[A] N'} (e : ∀ x, g (σ x) = g' (σ x)) : g = g' :=
  LinearMap.ext_on_range h.2.2.1 e
end Univ
end GlobalTheory.RingChain.FrobLin
