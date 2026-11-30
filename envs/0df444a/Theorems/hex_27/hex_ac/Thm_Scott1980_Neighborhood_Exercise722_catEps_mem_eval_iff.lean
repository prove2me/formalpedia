-- Prove2me | Theorems.hex_27.hex_ac.Thm_Scott1980_Neighborhood_Exercise722_catEps_mem_eval_iff
-- name    : Scott1980.Neighborhood.Exercise722.catEps_mem_eval_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:28.437057+00:00
-- url     : https://prove2.me/theorems/27acc777-1b7e-542d-9ab9-c3513ab0e633
-- title:
--   Exercise722: cat Eps mem eval iff
-- statement:
--   **Closed form for `eval`.** After reading `x`, the reachable `inl`-states mirror `M₁.eval x`, and
--   the reachable `inr`-states are exactly the `M₂`-states reachable from some prefix-split `x = u ++ v`
--   with the `M₁`-prefix `u` accepted. This is the engine behind `catEps_accepts`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L95-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L95-L174

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)

theorem Scott1980.Neighborhood.Exercise722.catEps_mem_eval_iff (x : List Bool) (s : σ₁ ⊕ σ₂) :
    s ∈ (catEps M₁ M₂).eval x ↔
      (∃ s₁, s = inl s₁ ∧ s₁ ∈ M₁.eval x) ∨
      (∃ t, s = inr t ∧ ∃ u v, x = u ++ v ∧ u ∈ M₁.accepts ∧ t ∈ M₂.eval v) := by sorry
