-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.read_nielsenEquivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:42.955356+00:00
-- url     : https://prove2.me/submissions/dea515f1-676a-4e9b-988e-09ce4e856478

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_f9.hex_4f.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenEquivalent_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution {x y : Fin n → Path M.base M.base}
    (h : BinaryLabelling.LoopNielsenEquivalent x y) :
    NielsenEquivalent (M.labeling.loopRead x) (M.labeling.loopRead y) := by
  exact M.labeling.loopNielsenEquivalent_read h
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
