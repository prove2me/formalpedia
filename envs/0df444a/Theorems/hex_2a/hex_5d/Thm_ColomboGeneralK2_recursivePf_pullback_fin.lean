-- Prove2me | Theorems.hex_2a.hex_5d.Thm_ColomboGeneralK2_recursivePf_pullback_fin
-- name    : ColomboGeneralK2.recursivePf_pullback_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:46.075264+00:00
-- url     : https://prove2.me/theorems/2a5df889-ff11-500e-a5ff-e86df02932f5
-- title:
--   Colombo General K2: recursive Pf pullback fin
-- statement:
--   The full symbolic `2m x 2s` AD-MS identity.  The `s` adjacent column pairs are
--   indexed by `Fin s`; every size-`m` subset contributes the determinant of its
--   literal selected square submatrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L492-L498
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L492-L498

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.recursivePf_pullback_fin {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R) :
    recursivePf m (pullbackFinset Z w Finset.univ) =
      ∑ S ∈ Finset.univ.powersetCard m,
        (∏ t ∈ S, w t) * selectedPairDetFinset Z S := by sorry
