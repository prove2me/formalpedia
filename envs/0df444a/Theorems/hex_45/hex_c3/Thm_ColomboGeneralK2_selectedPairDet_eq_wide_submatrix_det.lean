-- Prove2me | Theorems.hex_45.hex_c3.Thm_ColomboGeneralK2_selectedPairDet_eq_wide_submatrix_det
-- name    : ColomboGeneralK2.selectedPairDet_eq_wide_submatrix_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:30.855546+00:00
-- url     : https://prove2.me/theorems/45c3a5b2-a513-5d21-8150-93df798f5bc4
-- title:
--   Colombo General K2: selected Pair Det eq wide submatrix det
-- statement:
--   The selected-pair determinant is the determinant of that literal submatrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L48-L52
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L48-L52

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]

theorem ColomboGeneralK2.selectedPairDet_eq_wide_submatrix_det {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (pairs : List.Vector I m) :
    selectedPairDet Z pairs =
      ((widePairMatrix Z).submatrix id (selectedPairColumn pairs)).det := by sorry
