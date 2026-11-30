-- Prove2me | Theorems.hex_05.hex_cd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_eq_submatrix
-- name    : ColomboGeneralK2.groupedSelectedPairMatrix_eq_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:07.970358+00:00
-- url     : https://prove2.me/theorems/05cd7532-891d-59a0-a821-6b553c97d344
-- title:
--   Colombo General K2: grouped Selected Pair Matrix eq submatrix
-- statement:
--   The Colombo General K2 construction uses the grouped Selected Pair Matrix eq submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L118-L129
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L118-L129

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.groupedSelectedPairMatrix_eq_submatrix {R I : Type*} {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    groupedSelectedPairMatrix Z pairs =
      (selectedPairMatrix Z pairs).submatrix id (perfectShufflePerm m) := by sorry
