-- Prove2me | solution 1 for ColomboGeneralK2.sortedPairEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:38.970316+00:00
-- url     : https://prove2.me/submissions/bde10bd0-bd2c-47d9-a13c-223dcfae15f4

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) (h : Fin m) :
    ((sortedPairEquiv S hs h : {x // x ∈ S}) : I) =
      (sortedPairVectorOfCard S hs).get h := by
  rfl
end ColomboGeneralK2
