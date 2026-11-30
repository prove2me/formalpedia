-- Prove2me | solution 1 for ColomboGeneralK2.rhs_contraction_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:51.718322+00:00
-- url     : https://prove2.me/submissions/f7ba4292-7709-43c1-8745-2461f110fc81

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_48.hex_c2.Thm_ColomboGeneralK2_weighted_contraction_powerset_erase
import Theorems.hex_73.hex_1e.Thm_ColomboGeneralK2_contraction_expand_rhs

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (w : I → R)
    (U : Finset I) {t : I} (htU : t ∈ U) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        finsetADMSRhs n (eraseFirstPartnerRows Z k) w (U.erase t)) =
    ∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        finsetADMSRhs n (eraseFirstPartnerRows Z k) w U := by
  rw [contraction_expand_rhs, contraction_expand_rhs]
  exact weighted_contraction_powerset_erase Z w U htU
end ColomboGeneralK2
