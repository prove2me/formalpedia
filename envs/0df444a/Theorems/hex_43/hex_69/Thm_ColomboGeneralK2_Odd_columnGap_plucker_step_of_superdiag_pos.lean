-- Prove2me | Theorems.hex_43.hex_69.Thm_ColomboGeneralK2_Odd_columnGap_plucker_step_of_superdiag_pos
-- name    : ColomboGeneralK2.Odd.columnGap_plucker_step_of_superdiag_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:50.313149+00:00
-- url     : https://prove2.me/theorems/4369cd46-8bf9-40fe-84c9-3c8dc1304a5b
-- title:
--   Odd: column Gap plucker step of superdiag pos
-- statement:
--   The column-gap step with all five branch-support facts discharged from
--   the target diagonal and the absence of a northeast shadow zero.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L689-L714
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L689-L714

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.columnGap_plucker_step_of_superdiag_pos
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subCols : Fin (n + 2) ↪o Fin c),
      embeddingDispersion subCols < embeddingDispersion cols →
      DiagonalSupported S rows subCols →
        0 < matrixMinor A rows subCols) :
    0 < matrixMinor A rows cols := by sorry
