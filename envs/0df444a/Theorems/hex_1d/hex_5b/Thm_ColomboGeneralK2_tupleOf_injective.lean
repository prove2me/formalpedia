-- Prove2me | Theorems.hex_1d.hex_5b.Thm_ColomboGeneralK2_tupleOf_injective
-- name    : ColomboGeneralK2.tupleOf_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:05.005742+00:00
-- url     : https://prove2.me/theorems/1d5bd9e0-d413-44d4-acc2-779780f4cc67
-- title:
--   Colombo General K2: tuple Of injective
-- statement:
--   The Colombo General K2 construction uses the tuple Of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L109-L115
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L109-L115

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.tupleOf_injective {m s : Nat} (S : LabelSet m s) :
    Function.Injective (tupleOf S) := by sorry
