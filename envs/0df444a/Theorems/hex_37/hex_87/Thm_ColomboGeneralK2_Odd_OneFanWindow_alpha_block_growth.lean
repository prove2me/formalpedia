-- Prove2me | Theorems.hex_37.hex_87.Thm_ColomboGeneralK2_Odd_OneFanWindow_alpha_block_growth
-- name    : ColomboGeneralK2.Odd.OneFanWindow.alpha_block_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:09.119553+00:00
-- url     : https://prove2.me/theorems/37878b83-c1ac-4485-a608-99b76784971a
-- title:
--   One Fan Window: alpha block growth
-- statement:
--   Strict growth of left merge ranks along the selected column block.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L142-L153
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L142-L153

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.alpha_block_growth (W : OneFanWindow D) (hq : 0 < W.q) (t : Fin W.q) :
    (D.alpha (W.firstLabel hq) : Nat) + (t : Nat) ≤
      (D.alpha ⟨W.c + (t : Nat), by
        have := W.cq_le
        have := t.isLt
        omega⟩ : Nat) := by sorry
