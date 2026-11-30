-- Prove2me | Theorems.hex_0c.hex_e0.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_upperRight_zero
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_upperRight_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:07.419046+00:00
-- url     : https://prove2.me/theorems/0ce07db3-dc69-5fb9-8da1-c4120aca6327
-- title:
--   Odd: matrix Minor eq mul of upper Right zero
-- statement:
--   A zero upper-right block gives a sign-free factorization of a naturally
--   ordered minor into its prefix and suffix minors.  The formulation is fully
--   rectangular in the ambient matrix and arbitrary in both block sizes.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L78-L104
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L78-L104

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_upperRight_zero
    {r c a b : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin (a + b) ↪o Fin r) (cols : Fin (a + b) ↪o Fin c)
    (hzero : ∀ i : Fin a, ∀ j : Fin b,
      A (rows (Fin.castAdd b i)) (cols (Fin.natAdd a j)) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by sorry
