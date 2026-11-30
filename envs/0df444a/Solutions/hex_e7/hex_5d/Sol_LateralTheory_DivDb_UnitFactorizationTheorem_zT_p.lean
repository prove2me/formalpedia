-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.zT_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:32.28613+00:00
-- url     : https://prove2.me/submissions/906a0a6c-9741-427d-abc4-754bafe25d23

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_8e.hex_fc.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_pp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (T : Finset (Fin n)) (i : Fin n) :
    zT p T * p i = if i ∈ T then p i else 0 := by
  simp [zT, Finset.sum_mul, pp hp]
end LateralTheory.DivDb.UnitFactorizationTheorem
