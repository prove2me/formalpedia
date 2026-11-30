-- Prove2me | solution 1 for GlobalTheory.PrimLift.Etale.proj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:33:22.637399+00:00
-- url     : https://prove2.me/submissions/465cfc3d-4ad1-403d-9e2e-4934e2f83d31

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.PrimLift
namespace Etale
theorem _root_.solution (P : Set X → (X → ℂ) → Prop) (y : X) (c : ℂ) :
    Etale.proj P (Etale.mk P y c) = y := rfl
end Etale
end GlobalTheory.PrimLift
