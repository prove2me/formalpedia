-- Prove2me | Theorems.hex_39.hex_e0.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_prod_Ico_roots
-- name    : ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_prod_Ico_roots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:29.927811+00:00
-- url     : https://prove2.me/theorems/39e04bf5-c516-53b6-b4f4-0339eeeac84f
-- title:
--   One Fan Window: full Sliding At eq prod Ico roots
-- statement:
--   Reindex a full sliding product by its actual open-vector root offsets.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L503-L529
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L503-L529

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

theorem ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_prod_Ico_roots (W : OneFanWindow D)
    (v : Fin W.q) (y : ℝ) :
    fullSlidingAt D (W.rows v) y =
      (Ico ((v : Nat) + 1) ((v : Nat) + m - 1)).prod
        (fun n ↦ y - W.rootAt n) := by sorry
