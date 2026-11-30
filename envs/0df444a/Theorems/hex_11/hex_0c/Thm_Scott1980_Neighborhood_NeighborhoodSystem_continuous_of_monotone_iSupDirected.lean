-- Prove2me | Theorems.hex_11.hex_0c.Thm_Scott1980_Neighborhood_NeighborhoodSystem_continuous_of_monotone_iSupDirected
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.continuous_of_monotone_iSupDirected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:25:03.697563+00:00
-- url     : https://prove2.me/theorems/110c70dc-cf14-5e20-868f-e09646dd8982
-- title:
--   Neighborhood System: continuous of monotone i Sup Directed
-- statement:
--   **The converse of `continuous_toElementMap`/`continuous_monotone`, in domain-theoretic form.**
--   A monotone function that also preserves directed unions is topologically continuous — the standard
--   "Scott continuity ⟺ order-theoretic continuity" bridge, proved directly from algebraicity rather
--   than through a general topological-basis argument: given `x ∈ c⁻¹U`, decompose `x` as the directed
--   union of its principal approximants (`eq_iSupDirected_principal`); `c` preserving the union puts
--   `c x` there too, so openness of `U` finds a witness `Y` in *some* `c(↑X)` (`X ∈ x`); monotonicity of
--   `c` then transfers `Y ∈ c(↑X)` up to every `x' ∈ [X]`, giving `[X] ⊆ c⁻¹U`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L130-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L130-L152

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.continuous_of_monotone_iSupDirected {c : V₀.Element → V₁.Element} (hmono : Monotone c)
    (hsup : ∀ {I : Type u} [Nonempty I] (d : I → V₀.Element)
      (hdir : ∀ i j, ∃ k, d i ≤ d k ∧ d j ≤ d k)
      (hdir' : ∀ i j, ∃ k, c (d i) ≤ c (d k) ∧ c (d j) ≤ c (d k)),
      c (iSupDirected d hdir) = iSupDirected (fun i => c (d i)) hdir') :
    Continuous c := by sorry
