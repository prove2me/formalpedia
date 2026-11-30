-- Prove2me | Theorems.hex_37.hex_b0.Thm_ColomboGeneralK2_sum_tupleTerm_fiber
-- name    : ColomboGeneralK2.sum_tupleTerm_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:10.561193+00:00
-- url     : https://prove2.me/theorems/37b051d2-570b-5a4f-a0db-92ade9b37280
-- title:
--   Colombo General K2: sum tuple Term fiber
-- statement:
--   The Colombo General K2 construction uses the sum tuple Term fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L163-L219
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L163-L219

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.sum_tupleTerm_fiber {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R)
    (S : LabelSet m s) :
    (∑ x : {x : InjectiveTuple m s // tupleImage x = S}, tupleTerm Z w x.1.1) =
      (m.factorial : R) *
        ((∏ t ∈ S.1, w t) * selectedPairDetFinset Z S.1) := by sorry
