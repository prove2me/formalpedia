-- Prove2me | Theorems.hex_3e.hex_0a.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_frame
-- name    : ColomboGeneralK2.OddPlucker.natural_plucker_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:16.793325+00:00
-- url     : https://prove2.me/theorems/3e0aa653-ed5a-4434-bb68-98f2b359138a
-- title:
--   Odd Plucker: natural plucker frame
-- statement:
--   The Odd Plucker construction uses the natural plucker frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L678-L895
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean#L678-L895

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1000000

theorem ColomboGeneralK2.OddPlucker.natural_plucker_frame {n : Nat}
    {K : Type*} [Field K] (X : Matrix (Fin (n + 2)) (Fin (n + 3)) K)
    (p : Fin (n + 3)) (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2))
    (hD : (X.submatrix (middleEmb n) (commonColEmb p)).det ≠ 0) :
    denMinor X * targetMinor X p =
      smallJOneMinor X p hpLast * bigPJLastMinor X +
        smallJLastMinor X p * bigJOnePMinor X := by sorry
