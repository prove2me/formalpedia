-- Prove2me | Theorems.hex_3f.hex_ce.Thm_ColomboGeneralK2_OddPlucker_singleDenColFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.singleDenColFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:47.780148+00:00
-- url     : https://prove2.me/theorems/3fce9bdf-7143-5541-b9b4-5a5e7fcf12eb
-- title:
--   Odd Plucker: single Den Col Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the single Den Col Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L545-L569
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L545-L569

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.singleDenColFrameIndex_equiv {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 1)) :
    singleDenColFrameIndex p ((singleSumEquiv n).symm i) =
      interiorEmb n (qDen p hp0 hpLast i) := by sorry
