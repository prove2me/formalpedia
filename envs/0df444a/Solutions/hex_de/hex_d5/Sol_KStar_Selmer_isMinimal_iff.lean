-- Prove2me | solution 1 for KStar.Selmer.isMinimal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:47.007064+00:00
-- url     : https://prove2.me/submissions/7d7a5459-880e-4756-8e0d-3ed4a36ce385

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}
namespace KStar.Selmer
theorem _root_.solution [IsLocalRing R] (Φ : Matrix m n R) :
    IsMinimal Φ ↔ ∀ i j, Φ i j ∈ IsLocalRing.maximalIdeal R := by
  rw [IsMinimal, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
end KStar.Selmer
