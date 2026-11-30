-- Prove2me | Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
-- name    : ColomboGeneralK2.selectedComplementPairEquiv_apply_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:39.748148+00:00
-- url     : https://prove2.me/theorems/3c2c2faf-ea86-5105-be80-a209a6cab0fe
-- title:
--   Colombo General K2: selected Complement Pair Equiv apply left
-- statement:
--   The Colombo General K2 construction uses the selected Complement Pair Equiv apply left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L484-L489
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L484-L489

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.selectedComplementPairEquiv_apply_left {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2)
    (q : Fin m) :
    selectedComplementPairEquiv S hs hc (Sum.inl q) =
      (sortedPairVectorOfCard S hs).get q := by sorry

attribute [defeq] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
