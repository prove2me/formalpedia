-- Prove2me | Theorems.hex_1f.hex_1b.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_one_of_diagonalSupported
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_one_of_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:24.507136+00:00
-- url     : https://prove2.me/theorems/1f1bb281-5d1d-574a-abbb-3847eed57d72
-- title:
--   Odd: matrix Minor pos one of diagonal Supported
-- statement:
--   The order-one leaf follows directly from diagonal support.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L66-L73
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L66-L73

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_one_of_diagonalSupported
    {r c : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin 1 ↪o Fin r) (cols : Fin 1 ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols) :
    0 < matrixMinor A rows cols := by sorry
