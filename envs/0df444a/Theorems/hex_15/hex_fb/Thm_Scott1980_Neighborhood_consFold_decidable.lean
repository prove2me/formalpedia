-- Prove2me | Theorems.hex_15.hex_fb.Thm_Scott1980_Neighborhood_consFold_decidable
-- name    : Scott1980.Neighborhood.consFold_decidable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:36.518058+00:00
-- url     : https://prove2.me/theorems/15fb0fc6-9e86-5d2c-85b2-e78a4a42ee64
-- title:
--   Neighborhood: cons Fold decidable
-- statement:
--   **Consistency of the bitmask-selected sublist is recursively decidable.** Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L519-L526
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L519-L526

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.consFold_decidable (projFn fc : ℕ → ℕ)
    (hfc : ∀ s, fc s = 1 ↔ ∃ k, P.X k ⊆ P.X s.unpair.1 ∩ P.X s.unpair.2)
    (hprojp : Nat.Primrec projFn) (hfcp : Nat.Primrec fc) :
    RecDecidable (fun w =>
      V.mem (interFrom P V.master
        (List.map projFn (bitSelect (decodeList w.unpair.2) w.unpair.1)))) := by sorry
