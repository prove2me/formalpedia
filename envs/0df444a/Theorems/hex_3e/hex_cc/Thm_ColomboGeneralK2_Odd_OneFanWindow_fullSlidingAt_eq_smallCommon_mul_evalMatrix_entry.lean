-- Prove2me | Theorems.hex_3e.hex_cc.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_smallCommon_mul_evalMatrix_entry
-- name    : ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_smallCommon_mul_evalMatrix_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:13.021983+00:00
-- url     : https://prove2.me/theorems/3ecc9042-2f86-52c6-a9a5-ef8a07470d92
-- title:
--   One Fan Window: full Sliding At eq small Common mul eval Matrix entry
-- statement:
--   The exact common-factor decomposition of a full sliding polynomial in a
--   small one-fan window.  The remaining factor is exactly the basis supplied by
--   `OddSlidingRootBasis`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L534-L572
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L534-L572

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

theorem ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_smallCommon_mul_evalMatrix_entry
    (W : OneFanWindow D) (hq : W.q ≤ m - 1)
    (v : Fin W.q) (y : ℝ) :
    fullSlidingAt D (W.rows v) y = W.smallCommon y *
      OddSlidingRootBasis.evalMatrix W.q W.smallA W.smallB (fun _ ↦ y) v
        ⟨0, Nat.zero_lt_of_lt v.isLt⟩ := by sorry
