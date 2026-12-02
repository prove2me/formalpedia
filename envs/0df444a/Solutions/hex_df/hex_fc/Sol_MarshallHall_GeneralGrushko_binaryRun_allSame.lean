-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRun_allSame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:10:01.055302+00:00
-- url     : https://prove2.me/submissions/f6c0fdab-4c03-47c3-8c5f-a2ae9abe24b7

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    ∀ a ∈ v, binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) (v.head hv) := by
  exact hc.induction
    (p := fun a => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) (v.head hv))
    (carries := by
      intro a b hab ha
      exact hab.symm.trans ha)
    (initial := by intro; rfl)
end MarshallHall.GeneralGrushko
