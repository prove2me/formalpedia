-- Prove2me | Theorems.hex_14.hex_29.Thm_MarshallHall_GeneralGrushko_exists_null_binary_run
-- name    : MarshallHall.GeneralGrushko.exists_null_binary_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:50.543459+00:00
-- url     : https://prove2.me/theorems/1429a97e-7600-5124-b309-2348f7a087e1
-- title:
--   General Grushko: exists null binary run
-- statement:
--   The General Grushko construction uses the exists null binary run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L247-L272
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L247-L272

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

theorem MarshallHall.GeneralGrushko.exists_null_binary_run (u : List (Sum G H))
    (hu : u ≠ []) (hprod : factorWordProd (G := G) (H := H) u = 1) :
    ∃ v ∈ binaryRuns (G := G) (H := H) u,
      factorWordProd (G := G) (H := H) v = 1 := by sorry
