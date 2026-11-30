-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:55.654014+00:00
-- url     : https://prove2.me/submissions/45a4dadf-8221-4367-b66e-0ada172ee29e

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]
omit [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List.Vector I m) (row col : Fin (2 * m)) :
    selectedPairMatrix Z pairs row col =
      let qside := (pairColumnEquiv m).symm col
      Z (pairs.get qside.1) row qside.2 :=
  rfl
end ColomboGeneralK2
