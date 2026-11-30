-- Prove2me | Theorems.hex_37.hex_4d.Thm_Scott1980_Neighborhood_atomU_eq_genAtom
-- name    : Scott1980.Neighborhood.atomU_eq_genAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:02.72534+00:00
-- url     : https://prove2.me/theorems/374d54cc-e447-5377-be66-69b1da81f29e
-- title:
--   Neighborhood: atom U eq gen Atom
-- statement:
--   **`atomU` coincides with the generic atom construction on `Yseq`/`U.master`.** This is the
--   payoff of the whole `split`/disjointness apparatus: it lets every later argument treat
--   `atomU` and `genAtom` uniformly (in particular, `genAtom_forward` and `genAtom_self` — proved once,
--   generically — now apply verbatim to the `U`-side atoms too).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L486-L490
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L486-L490

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit

theorem Scott1980.Neighborhood.atomU_eq_genAtom (δ : ℕ → Bool) :
    ∀ n, atomU split X Δ δ n = genAtom (Yseq split X Δ) U.master δ n
  := by sorry
