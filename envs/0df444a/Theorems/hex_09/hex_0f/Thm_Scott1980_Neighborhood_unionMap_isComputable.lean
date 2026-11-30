-- Prove2me | Theorems.hex_09.hex_0f.Thm_Scott1980_Neighborhood_unionMap_isComputable
-- name    : Scott1980.Neighborhood.unionMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:09.091254+00:00
-- url     : https://prove2.me/theorems/090f8b37-d2ae-5898-9b01-51fc2f8733c4
-- title:
--   Neighborhood: union Map is Computable
-- statement:
--   **Exercise 7.20 (Scott's first question) — `union` is computable.** Given `P : Computable
--   Presentation 𝒟` with a primitive-recursive consistency decider `consV`, `union` is a computable map
--   between the canonical presentations of `ℙℙ𝒟` and `ℙ𝒟` (Proposition 7.10). The inner consistency
--   decider of `ℙ𝒟` (needed to build the `ℙℙ𝒟` presentation) is the constant decider `fun _ => 1`,
--   correct because the empty union (`code 0`, `Y₀ = ∅`) lies below every `ℙ𝒟`-neighbourhood. The
--   relation is in fact recursively *decidable* (a nested bounded `∀∀∃` over `P.incl_computable`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L192-L210
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L192-L210

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.unionMap_isComputable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
    (consV : ℕ → ℕ) (hconsVp : Nat.Primrec consV)
    (hconsVs : ∀ a b, consV (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    IsComputableMap
      (V.PowerDomain.PDPresentation (V.PDPresentation P consV hconsVp hconsVs)
        (fun _ => 1) (Nat.Primrec.const 1)
        (fun a b => ⟨fun _ => ⟨0, by
            show V.Ypd P 0 ⊆ _
            rw [V.Ypd_zero P]; exact Set.empty_subset _⟩,
          fun _ => rfl⟩))
      (V.PDPresentation P consV hconsVp hconsVs)
      (unionMap V) := by sorry
