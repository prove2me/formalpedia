-- Prove2me | solution 1 for ColomboGeneralK2.Odd.isTotallyNonnegative_of_supportedSolidMinorsPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:47.582613+00:00
-- url     : https://prove2.me/submissions/b273dd04-c5ff-4b94-8000-7192d8339bf8

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_89.hex_91.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_diagonalSupported
import Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S) :
    IsTotallyNonnegative A := by
  intro k rows cols
  by_cases hsupp : DiagonalSupported S rows cols
  · exact (matrixMinor_pos_of_diagonalSupported S hsolid rows cols hsupp).le
  · rw [matrixMinor_eq_zero_of_not_diagonalSupported S rows cols hsupp]
end ColomboGeneralK2.Odd
