-- Prove2me | Theorems.hex_1e.hex_3c.Thm_ColomboGeneralK2_p4_hcompl_of_natural_normalized
-- name    : ColomboGeneralK2.p4_hcompl_of_natural_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:07.182846+00:00
-- url     : https://prove2.me/theorems/1e3c4509-d1bf-5daa-8638-d5586b39a1ee
-- title:
--   Colombo General K2: p4 hcompl of natural normalized
-- statement:
--   Exact quantified `hcompl` shape obtained from the natural low/high split.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L706-L720
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L706-L720

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.p4_hcompl_of_natural_normalized
    {R : Type*} [CommRing R] {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → R)
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → R)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (C : Matrix (Fin 4) (Fin (2 * m)) R)
    (hX : naturalReindexedX X = A * normalizedTop C)
    (hY : naturalReindexedY Y = normalizedKernel C)
    (V : R) (hV : A.det = V) :
    ∀ S ∈ (Finset.univ : Finset (Fin (m + 2))).powersetCard m,
      selectedPairDetFinset X S =
        V * selectedPairDetFinset (m := 2) Y Sᶜ := by sorry
