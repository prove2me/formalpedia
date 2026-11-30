-- Prove2me | Theorems.hex_07.hex_fa.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallA_lt_smallB
-- name    : ColomboGeneralK2.Odd.OneFanWindow.smallA_lt_smallB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:41.532123+00:00
-- url     : https://prove2.me/theorems/07face25-698a-5580-8fca-495b507ed034
-- title:
--   One Fan Window: small A lt small B
-- statement:
--   The early and late root lists satisfy the strict cross ordering required
--   by `OddSlidingRootBasis`.  The proof accounts for the repeated exterior
--   anchors directly; no global strictness of the open vector is assumed.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L577-L611
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L577-L611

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

theorem ColomboGeneralK2.Odd.OneFanWindow.smallA_lt_smallB (W : OneFanWindow D) (hq : W.q ≤ m - 1)
    (i j : Nat) (hij : i < j) (hj : j < W.q) :
    W.smallA j < W.smallB i := by sorry
