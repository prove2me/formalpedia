-- Prove2me | Theorems.hex_24.hex_79.Thm_ColomboGeneralK2_Odd_bigPJ_gap_diagonalSupported
-- name    : ColomboGeneralK2.Odd.bigPJ_gap_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:47.718202+00:00
-- url     : https://prove2.me/theorems/247900c8-6203-544c-b080-9c8fdc98cfd7
-- title:
--   Odd: big PJ gap diagonal Supported
-- statement:
--   Under a positive superdiagonal, the full first Pluecker big minor is
--   supported.  At the inserted gap value, lower-endpoint support comes from the
--   old superdiagonal and upper-endpoint support from the old diagonal, with
--   monotonicity interpolating between the two columns.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L565-L623
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L565-L623

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.bigPJ_gap_diagonalSupported
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S rows
      ((Fin.succOrderEmb (n + 2)).comp (insertGapOrderEmb cols i hgap)) := by sorry
