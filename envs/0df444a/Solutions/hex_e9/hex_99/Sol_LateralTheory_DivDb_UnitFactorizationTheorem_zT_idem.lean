-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.zT_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:57.418028+00:00
-- url     : https://prove2.me/submissions/4b682167-df8a-4088-a5b6-d4c218249d08

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_e7.hex_5d.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_p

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
theorem _root_.solution (hp : Sys p) (T : Finset (Fin n)) : zT p T * zT p T = zT p T := by
  have h : zT p T * zT p T = ∑ j ∈ T, zT p T * p j := Finset.mul_sum _ _ _
  rw [h]
  exact Finset.sum_congr rfl fun j hj => by rw [zT_p hp, if_pos hj]
end LateralTheory.DivDb.UnitFactorizationTheorem
