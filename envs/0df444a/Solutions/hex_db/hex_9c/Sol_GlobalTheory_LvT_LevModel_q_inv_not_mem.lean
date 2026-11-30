-- Prove2me | solution 1 for GlobalTheory.LvT.LevModel.q_inv_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:39:11.234927+00:00
-- url     : https://prove2.me/submissions/f6dff8c0-1634-4ded-b28a-dd6c37994187

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LevModel
theorem _root_.solution (Lc : LocF q F) : ((q : Lc.K))⁻¹ ∉ Lc.O := by
  intro h
  have h1 : Lc.res 1 = 0 := (Lc.res_ker 1).2 ⟨⟨_, h⟩, by
    show (1 : Lc.K) = (q : Lc.K) * (q : Lc.K)⁻¹
    rw [mul_inv_cancel₀ Lc.q_ne]⟩
  rw [map_one] at h1
  exact one_ne_zero h1
end GlobalTheory.LvT.LevModel
