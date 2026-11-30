-- Prove2me | Theorems.hex_47.hex_62.Thm_Montgomery_step_pos
-- name    : Montgomery.step_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:48:07.89496+00:00
-- url     : https://prove2.me/theorems/47623bb5-626b-4344-ae86-0158f76d01ac
-- title:
--   Montgomery: step pos
-- statement:
--   One step for a least correction `z us > 0`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L233-L373
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L233-L373

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.step_pos (hG : IsPartite G part) {v : V} {j : Fin r} (hv : part v = j) (z : V → ℝ)
    (s : ℝ) (hs : ∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z u = s) {us : V} (husN : G.Adj v us)
    (hpos : 0 < z us) (hmin : ∀ u, G.Adj v u → z u ≠ 0 → |z us| ≤ |z u|) :
    ∃ (z' : V → ℝ) (s' : ℝ) (𝒜₀ : List ((Fin r → V) × ℝ)) (ℬ₀ : List (V × V × ℝ)),
      SplitOK G part v j 𝒜₀ ℬ₀ ∧ SignOK j z 𝒜₀ ℬ₀ ∧ (∀ u, z' u = 0 ∨ 0 < z' u * z u) ∧
      z' us = 0 ∧ (∀ i, i ≠ j → ∑ u ∈ nbrIn G part v i, z' u = s') ∧
      ∀ u, z u = splitValue j 𝒜₀ ℬ₀ u + z' u := by sorry
