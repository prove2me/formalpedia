-- Prove2me | Theorems.hex_0b.hex_ef.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_left
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamBlockRotate_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:20.459475+00:00
-- url     : https://prove2.me/theorems/0bef785a-16f5-5051-9c77-05c99d6155e1
-- title:
--   Fan Minor Window: seam Block Rotate left
-- statement:
--   The Fan Minor Window construction uses the seam Block Rotate left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L379-L394
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L379-L394

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamBlockRotate_left (W : FanMinorWindow D) (hq : 0 < W.q)
    (t : Fin W.q) (ht : W.b ≤ (t : Nat)) :
    W.seamBlockRotate t =
      Fin.castAdd W.b ⟨(t : Nat) - W.b, by
        have ht' := t.isLt
        change (t : Nat) < W.ell + W.b at ht'
        omega⟩ := by sorry
