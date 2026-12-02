-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_nielsen_separated_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:50.011528+00:00
-- url     : https://prove2.me/submissions/08b46a2a-dbd6-4d46-bdb0-d9eb89191ca2

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_2b.hex_92.Thm_MarshallHall_GeneralGrushko_hasSeparatedReduction_of_hasNielsenSeparatedReduction
import Theorems.hex_03.hex_f1.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add_of_separated_reduction

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    [Group.FG G] [Group.FG H]
    (hred : HasNielsenSeparatedReduction (G := G) (H := H)) :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H :=
  rank_coprod_eq_add_of_separated_reduction
    (hasSeparatedReduction_of_hasNielsenSeparatedReduction hred)
end MarshallHall.GeneralGrushko
