-- Prove2me | Theorems.hex_19.hex_09.Thm_ColomboGeneralK2_naturalReindexedX_selected_left
-- name    : ColomboGeneralK2.naturalReindexedX_selected_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:27.931239+00:00
-- url     : https://prove2.me/theorems/1909a810-689d-4a1b-a32e-401577dab544
-- title:
--   Colombo General K2: natural Reindexed X selected left
-- statement:
--   Selecting the left branch of the natural shuffle recovers the literal
--   production selected-pair matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L613-L624
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L613-L624

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.naturalReindexedX_selected_left
    {R : Type*} {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → R)
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2) :
    (naturalReindexedX X).submatrix id
        (naturalFinsetShuffle S hs hc ∘ Sum.inl) =
      selectedPairMatrix X (sortedPairVectorOfCard S hs) := by sorry
