-- Prove2me | Theorems.hex_41.hex_91.Thm_ColomboGeneralK2_selectedPairDet_owner_laplace
-- name    : ColomboGeneralK2.selectedPairDet_owner_laplace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:24.546433+00:00
-- url     : https://prove2.me/theorems/41914029-2b18-5611-9f8f-38122abd435b
-- title:
--   Colombo General K2: selected Pair Det owner laplace
-- statement:
--   Row-zero Laplace expansion grouped by the selected pair owning the chosen
--   column.  The mate column is at reduced index `2*h` after deleting either the
--   left or right column.  Consequently its parity contributes no `h`-dependent
--   sign, and the two side choices combine to the displayed wedge.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L254-L292
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L254-L292

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]

theorem ColomboGeneralK2.selectedPairDet_owner_laplace {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) :
    selectedPairDet Z pairs =
      ∑ h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z (pairs.get h) 0 (Fin.succ k) *
          selectedPairDet (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by sorry
