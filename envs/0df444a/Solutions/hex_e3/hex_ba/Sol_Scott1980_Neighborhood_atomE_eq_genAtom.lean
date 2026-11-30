-- Prove2me | solution 1 for Scott1980.Neighborhood.atomE_eq_genAtom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:15:19.326333+00:00
-- url     : https://prove2.me/submissions/a107b175-36a9-4a1c-b7a7-ce5666d92f6e

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_b2.hex_0d.Thm_Scott1980_Neighborhood_atomE_succ_eq

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) :
    ∀ n, atomE E split X Δ δ n = genAtom (YseqE E split X Δ) E.master δ n
  | 0 => rfl
  | (n + 1) => by
      rw [atomE_succ_eq E split X Δ hΔ hEmne hsplit, solution δ n]; rfl
end Scott1980.Neighborhood
