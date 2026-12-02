-- Prove2me | Theorems.hex_03.hex_f1.Thm_MarshallHall_GeneralGrushko_rank_coprod_eq_add_of_separated_reduction
-- name    : MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_separated_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:51.288315+00:00
-- url     : https://prove2.me/theorems/03f11fa5-2612-572b-b346-713a023e4171
-- title:
--   General Grushko: rank coprod eq add of separated reduction
-- statement:
--   Once the separated-generators theorem is available, the elementary
--   factorwise bounds assemble into full rank additivity.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L367-L390
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L367-L390

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko

theorem MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_separated_reduction
    [Group.FG G] [Group.FG H]
    (hred : HasSeparatedReduction (G := G) (H := H)) :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry
