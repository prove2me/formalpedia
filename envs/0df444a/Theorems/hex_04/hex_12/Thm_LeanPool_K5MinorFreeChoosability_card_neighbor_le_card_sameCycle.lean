-- Prove2me | Theorems.hex_04.hex_12.Thm_LeanPool_K5MinorFreeChoosability_card_neighbor_le_card_sameCycle
-- name    : LeanPool.K5MinorFreeChoosability.card_neighbor_le_card_sameCycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:08:52.677003+00:00
-- url     : https://prove2.me/theorems/0412a299-ccd7-599b-87f4-c458623c7e78
-- title:
--   K5 Minor Free Choosability: card neighbor le card same Cycle
-- statement:
--   Every rotation cycle contains all darts at its vertex.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L42-L50
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean#L42-L50

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}

theorem LeanPool.K5MinorFreeChoosability.card_neighbor_le_card_sameCycle [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (d : G.Dart) :
    Nat.card {u // G.Adj d.fst u} ≤ Nat.card {e // SameCycle σ d e} := by sorry
