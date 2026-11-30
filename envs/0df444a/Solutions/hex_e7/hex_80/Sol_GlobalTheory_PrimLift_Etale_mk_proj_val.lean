-- Prove2me | solution 1 for GlobalTheory.PrimLift.Etale.mk_proj_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:49.316263+00:00
-- url     : https://prove2.me/submissions/5c884316-2a6f-4e11-b3a0-7cc928afad7e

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
theorem _root_.solution {P : Set X → (X → ℂ) → Prop} (e : Etale P) :
    Etale.mk P (Etale.proj P e) e.val = e := rfl
end Etale
end GlobalTheory.PrimLift
