-- Prove2me | solution 1 for V7.Stage4AboveTwo.budgetExponent_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:56.149248+00:00
-- url     : https://prove2.me/submissions/e28fdb6a-6c2a-406e-8a84-a35334f4b7cb

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < aboveBudgetExponent p := by
  unfold aboveBudgetExponent
  exact div_pos (by linarith) (by linarith)
end V7.Stage4AboveTwo
