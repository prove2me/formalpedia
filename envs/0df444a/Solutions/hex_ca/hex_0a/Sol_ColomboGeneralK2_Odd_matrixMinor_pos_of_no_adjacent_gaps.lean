-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_of_no_adjacent_gaps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:52:04.374034+00:00
-- url     : https://prove2.me/submissions/6d14cbf4-a123-4164-ad0d-2d0ee86da439

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_e1.hex_7a.Thm_ColomboGeneralK2_Odd_eq_intervalOrderEmb_of_not_hasAdjacentGap

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin (k + 1) ↪o Fin r) (cols : Fin (k + 1) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hrows : ¬ HasAdjacentGap rows) (hcols : ¬ HasAdjacentGap cols) :
    0 < matrixMinor A rows cols := by
  obtain ⟨rowStart, hrow, rfl⟩ :=
    eq_intervalOrderEmb_of_not_hasAdjacentGap rows hrows
  obtain ⟨colStart, hcol, rfl⟩ :=
    eq_intervalOrderEmb_of_not_hasAdjacentGap cols hcols
  exact hsolid (k + 1) rowStart colStart hrow hcol hsupp
end ColomboGeneralK2.Odd
