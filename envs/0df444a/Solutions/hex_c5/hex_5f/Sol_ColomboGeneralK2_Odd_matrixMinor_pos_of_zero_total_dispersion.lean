-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_of_zero_total_dispersion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:39.362799+00:00
-- url     : https://prove2.me/submissions/5f9c528f-1c4f-4f6d-9f96-fa30a377cc59

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_bd.hex_94.Thm_ColomboGeneralK2_Odd_embeddingDispersion_eq_zero_iff
import Theorems.hex_ca.hex_0a.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_no_adjacent_gaps

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin (k + 1) ↪o Fin r) (cols : Fin (k + 1) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hdisp : embeddingDispersion rows + embeddingDispersion cols = 0) :
    0 < matrixMinor A rows cols := by
  rw [Nat.add_eq_zero_iff] at hdisp
  exact matrixMinor_pos_of_no_adjacent_gaps S hsolid rows cols hsupp
    ((embeddingDispersion_eq_zero_iff rows).mp hdisp.1)
    ((embeddingDispersion_eq_zero_iff cols).mp hdisp.2)
end ColomboGeneralK2.Odd
