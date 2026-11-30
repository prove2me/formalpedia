-- Prove2me | Theorems.hex_3c.hex_c9.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_block_growth
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.beta_block_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:33.524234+00:00
-- url     : https://prove2.me/theorems/3cc9fcd9-95d1-4271-b6b0-68f0331222ed
-- title:
--   Fan Minor Window: beta block growth
-- statement:
--   Strict growth of right merge ranks up to the final selected right label.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L182-L205
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L182-L205

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.beta_block_growth (W : FanMinorWindow D) (hb : 0 < W.b)
    (t : Fin W.b) :
    (D.beta ⟨W.c + (t : Nat), by
      have := W.cb_le
      have := t.isLt
      omega⟩ : Nat) + (W.b - 1 - (t : Nat)) ≤
      (D.beta ⟨W.c + W.b - 1, by
        have := W.cb_le
        omega⟩ : Nat) := by sorry
