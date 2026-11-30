-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.Lev.val_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:00.015039+00:00
-- url     : https://prove2.me/submissions/7d0f260d-bd2b-4ab7-b2bf-2b96c5a65b19

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
variable {M}
namespace GlobalTheory.ShapeNeg
namespace Lev
theorem _root_.solution {c : O} : (0 : Lev M c).val = 0 := rfl
end Lev
end GlobalTheory.ShapeNeg
