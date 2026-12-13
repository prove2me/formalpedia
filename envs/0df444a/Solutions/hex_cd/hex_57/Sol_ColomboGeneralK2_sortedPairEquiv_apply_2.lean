-- Prove2me | solution 2 for ColomboGeneralK2.sortedPairEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.292206+00:00
-- url     : https://prove2.me/submissions/abee580c-725c-4c24-b277-f2d552f12ae1

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
theorem solution {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) (h : Fin m) :
    ((sortedPairEquiv S hs h : {x // x ∈ S}) : I) =
      (sortedPairVectorOfCard S hs).get h := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sortedPairVectorOfCard; try unfold get; first | rfl | simp_all | ring | omega | grind | aesop)
