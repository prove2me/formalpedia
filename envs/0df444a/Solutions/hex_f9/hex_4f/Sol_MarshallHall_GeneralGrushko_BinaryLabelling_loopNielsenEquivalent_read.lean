-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:25.949296+00:00
-- url     : https://prove2.me/submissions/e4ac744e-99ab-4dd3-a4c2-b3b5b0eb9436

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_bc.hex_b5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenStep_read

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
theorem _root_.solution {b : V} {n : ℕ}
    {x y : Fin n → Path b b} (h : LoopNielsenEquivalent x y) :
    NielsenEquivalent (L.loopRead x) (L.loopRead y) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | single hstep => exact Relation.ReflTransGen.single (loopNielsenStep_read L hstep)
  | trans h₁ h₂ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₁ ih₂
end MarshallHall.GeneralGrushko.BinaryLabelling
