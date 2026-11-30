-- Prove2me | Theorems.hex_18.hex_c2.Thm_ColomboGeneralK2_OddPlucker_pairPJLastColFrameIndex_equiv
-- name    : ColomboGeneralK2.OddPlucker.pairPJLastColFrameIndex_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:37:46.457696+00:00
-- url     : https://prove2.me/theorems/18c283d2-9e54-441c-8967-6edcabc1eb75
-- title:
--   Odd Plucker: pair PJLast Col Frame Index equiv
-- statement:
--   The Odd Plucker construction uses the pair PJLast Col Frame Index equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L401-L445
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L401-L445

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.OddPlucker.pairPJLastColFrameIndex_equiv {n : Nat} (p : Fin (n + 3))
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 2)) :
    pairPJLastColFrameIndex p ((pairSumEquiv n).symm i) =
      Fin.succOrderEmb (n + 2) (qBigPJLast p hp0 i) := by sorry
