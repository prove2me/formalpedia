-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.p_Dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:09:28.796069+00:00
-- url     : https://prove2.me/submissions/6c4e3527-807e-4ffd-be33-304d1375392c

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
theorem _root_.solution (hp : Sys p) (d : Fin n → C) (i : Fin n) : p i * Dg p d = d i • p i := by
  simp [Dg, Finset.mul_sum, mul_smul_comm, pp hp]
end LateralTheory.DivDb.UnitFactorizationTheorem
