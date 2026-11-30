-- Prove2me | Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
-- name    : ColomboGeneralK2.groupedSelectedPairMatrix_det_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:34.202828+00:00
-- url     : https://prove2.me/theorems/1d00d176-aa73-5d65-a11a-c290328069a9
-- title:
--   Colombo General K2: grouped Selected Pair Matrix det three
-- statement:
--   The Colombo General K2 construction uses the grouped Selected Pair Matrix det three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L243-L248
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L243-L248

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.groupedSelectedPairMatrix_det_three {R I : Type*} [CommRing R]
    (Z : I → Fin 6 → Fin 2 → R) (pairs : List.Vector I 3) :
    (groupedSelectedPairMatrix Z pairs).det =
      -(selectedPairMatrix Z pairs).det := by sorry
