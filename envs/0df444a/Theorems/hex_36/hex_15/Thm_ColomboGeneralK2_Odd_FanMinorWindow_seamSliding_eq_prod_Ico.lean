-- Prove2me | Theorems.hex_36.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamSliding_eq_prod_Ico
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_prod_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:54.89299+00:00
-- url     : https://prove2.me/theorems/3615724e-1348-5dd3-acaa-6a27aae2695a
-- title:
--   Fan Minor Window: seam Sliding eq prod Ico
-- statement:
--   The Fan Minor Window construction uses the seam Sliding eq prod Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L111-L119
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L111-L119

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_prod_Ico (W : FanMinorWindow D) (v : Fin W.q) (y : ℝ) :
    W.seamSliding v y =
      ∏ k ∈ Ico ((v : Nat) + 1) ((v : Nat) + 1 + (m - 2)),
        (y - W.seamKnot k) := by sorry
