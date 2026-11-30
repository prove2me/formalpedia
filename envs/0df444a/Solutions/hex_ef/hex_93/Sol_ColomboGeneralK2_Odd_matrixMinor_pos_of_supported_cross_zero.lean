-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_cross_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:03.857203+00:00
-- url     : https://prove2.me/submissions/f5760acb-fefc-46e2-83d9-efb9bab5be46

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_5a.hex_5a.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_supported_cross_zero

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.castAdd (b + 1) (Fin.last a)))
      (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) = 0)
    (hprefix : 0 < matrixMinor A
      (prefixOrderEmb rows) (prefixOrderEmb cols))
    (hsuffix : 0 < matrixMinor A
      (suffixOrderEmb rows) (suffixOrderEmb cols)) :
    0 < matrixMinor A rows cols := by
  rw [matrixMinor_eq_mul_of_supported_cross_zero S rows cols hsupp hcross]
  exact mul_pos hprefix hsuffix
end ColomboGeneralK2.Odd
