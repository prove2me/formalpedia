-- Prove2me | Theorems.hex_0e.hex_5a.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_left_eq
-- name    : ColomboGeneralK2.Odd.OneFanWindow.cols_left_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:27.686319+00:00
-- url     : https://prove2.me/theorems/0e5a68a3-f0e6-4989-b80d-2f7376a0ec69
-- title:
--   One Fan Window: cols left eq
-- statement:
--   The selected left column is the corresponding natural left column.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L71-L79
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L71-L79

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

theorem ColomboGeneralK2.Odd.OneFanWindow.cols_left_eq (W : OneFanWindow D) (hside : W.side = .left)
    (t : Fin W.q) :
    W.cols t = twoFanColumnEquiv m (Sum.inl ⟨W.c + (t : Nat), by
      have := W.cq_le
      have := t.isLt
      omega⟩) := by sorry
