-- Prove2me | Theorems.hex_05.hex_cd.Thm_ColomboGeneralK2_completionMatrix_submatrix_shuffle
-- name    : ColomboGeneralK2.completionMatrix_submatrix_shuffle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:52.22687+00:00
-- url     : https://prove2.me/theorems/05cd6de4-8f53-4a26-ae51-ca53b002c426
-- title:
--   Colombo General K2: completion Matrix submatrix shuffle
-- statement:
--   The Colombo General K2 construction uses the completion Matrix submatrix shuffle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L99-L109
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L99-L109

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.completionMatrix_submatrix_shuffle
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    (completionMatrix C e).submatrix id e =
      Matrix.fromBlocks
        ((normalizedTop C).submatrix id (e ∘ Sum.inl))
        ((normalizedTop C).submatrix id (e ∘ Sum.inr)) 0 1 := by sorry
