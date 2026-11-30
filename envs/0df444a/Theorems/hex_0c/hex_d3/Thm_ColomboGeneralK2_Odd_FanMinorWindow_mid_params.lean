-- Prove2me | Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.mid_params
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:48.224305+00:00
-- url     : https://prove2.me/theorems/0cd31665-2198-56ce-8c79-a045b4282fdb
-- title:
--   Fan Minor Window: mid params
-- statement:
--   The Fan Minor Window construction uses the mid params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L423-L426
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean#L423-L426

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.mid_params (W : FanMinorWindow D) (hell : 0 < W.ell) (hb : 0 < W.b) :
    (W.mid hell hb).ell = W.ell - 1 ∧ (W.mid hell hb).b = W.b - 1 ∧
      (W.mid hell hb).rho = W.rho + 1 := by sorry
