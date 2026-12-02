-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryRuns_ne_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:53.340154+00:00
-- url     : https://prove2.me/submissions/694fb2eb-ae8a-48dd-9f61-b1c59cdfae9e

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
theorem _root_.solution {u : List (Sum G H)} {v : List (Sum G H)}
    (hv : v ∈ binaryRuns (G := G) (H := H) u) : v ≠ [] := by
  exact List.ne_nil_of_mem_splitBy hv
end MarshallHall.GeneralGrushko
