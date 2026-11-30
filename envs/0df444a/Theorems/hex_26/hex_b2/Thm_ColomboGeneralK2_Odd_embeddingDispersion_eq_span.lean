-- Prove2me | Theorems.hex_26.hex_b2.Thm_ColomboGeneralK2_Odd_embeddingDispersion_eq_span
-- name    : ColomboGeneralK2.Odd.embeddingDispersion_eq_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:51.715206+00:00
-- url     : https://prove2.me/theorems/26b2dd97-2411-5ea0-bb7c-30d5e48c501c
-- title:
--   Odd: embedding Dispersion eq span
-- statement:
--   Telescoping form of the dispersion.  This turns endpoint changes in the
--   natural Pluecker frames into literal strict decreases of the induction
--   measure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L235-L268
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L235-L268

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.embeddingDispersion_eq_span {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) :
    embeddingDispersion e =
      (e (Fin.last k) : Nat) - (e 0 : Nat) - k := by sorry
