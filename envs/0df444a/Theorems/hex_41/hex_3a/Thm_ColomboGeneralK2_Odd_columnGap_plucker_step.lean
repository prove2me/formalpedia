-- Prove2me | Theorems.hex_41.hex_3a.Thm_ColomboGeneralK2_Odd_columnGap_plucker_step
-- name    : ColomboGeneralK2.Odd.columnGap_plucker_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:01.49628+00:00
-- url     : https://prove2.me/theorems/413afa1b-3472-451c-9a52-23f82f5e176c
-- title:
--   Odd: column Gap plucker step
-- statement:
--   A complete, strictly well-founded column-gap Pluecker step.
--
--   The five support premises record only the combinatorial fact that the common
--   frame and first-branch minors have supported diagonals; they contain no sign
--   information.  Every sign is obtained from either the strictly lower-order
--   hypothesis or the same-order hypothesis at a strictly smaller dispersion.
--   The remaining same-order cross minor is split into the supported/structural-
--   zero cases inside the proof.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L413-L505
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L413-L505

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.columnGap_plucker_step
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat))
    (hDsup : DiagonalSupported S
      ((OddPlucker.middleEmb n).comp rows)
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)))
    (hdenSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.interiorEmb n).comp
        (insertGapOrderEmb cols i hgap)))
    (hsmallSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb cols i hgap)))
    (hbigSup : DiagonalSupported S rows
      ((Fin.succOrderEmb (n + 2)).comp
        (insertGapOrderEmb cols i hgap)))
    (hcrossSmallSup : DiagonalSupported S
      ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subCols : Fin (n + 2) ↪o Fin c),
      embeddingDispersion subCols < embeddingDispersion cols →
      DiagonalSupported S rows subCols →
        0 < matrixMinor A rows subCols) :
    0 < matrixMinor A rows cols := by sorry
