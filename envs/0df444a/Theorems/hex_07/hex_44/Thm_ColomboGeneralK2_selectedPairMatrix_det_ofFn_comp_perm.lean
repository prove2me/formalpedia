-- Prove2me | Theorems.hex_07.hex_44.Thm_ColomboGeneralK2_selectedPairMatrix_det_ofFn_comp_perm
-- name    : ColomboGeneralK2.selectedPairMatrix_det_ofFn_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:34:55.851053+00:00
-- url     : https://prove2.me/theorems/0744b556-a8a2-5522-8fa9-03fdb52ecce8
-- title:
--   Colombo General K2: selected Pair Matrix det of Fn comp perm
-- statement:
--   Relabelling whole adjacent pairs does not change the selected determinant.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L38-L57
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnFinite.lean#L38-L57

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.selectedPairMatrix_det_ofFn_comp_perm {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (x : Fin m → Fin s)
    (σ : Equiv.Perm (Fin m)) :
    (selectedPairMatrix Z (List.Vector.ofFn (x ∘ σ))).det =
      (selectedPairMatrix Z (List.Vector.ofFn x)).det := by sorry
