-- Prove2me | Theorems.hex_1b.hex_5e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_diagonalSupported_general
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.br_diagonalSupported_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:53.980145+00:00
-- url     : https://prove2.me/theorems/1b5e5510-88ef-50d7-940c-5d310fd60fa5
-- title:
--   Fan Minor Window: br diagonal Supported general
-- statement:
--   Diagonal support is inherited by the bottom-right deletion, including
--   the boundary case `ell=1` where the neighbour becomes right-only.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L137-L170
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L137-L170

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.br_diagonalSupported_general (W : FanMinorWindow D)
    (hell : 0 < W.ell)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.br hell).fanRows (W.br hell).fanCols := by sorry
