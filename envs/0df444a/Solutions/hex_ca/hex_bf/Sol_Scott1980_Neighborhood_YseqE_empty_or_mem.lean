-- Prove2me | solution 1 for Scott1980.Neighborhood.YseqE_empty_or_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:05.37205+00:00
-- url     : https://prove2.me/submissions/ba15f5b8-656b-4e1d-be05-72419e0eab3f

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
import Theorems.hex_67.hex_af.Thm_Scott1980_Neighborhood_atomE_invariant

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit
namespace Scott1980.Neighborhood
theorem _root_.solution (hEpos : E.IsPositive) (hEdiff : E.DiffClosed) (n : ℕ) :
    YseqE E split X Δ n = ∅ ∨ E.mem (YseqE E split X Δ n) := by
  by_cases hne : (YseqE E split X Δ n).Nonempty
  · exact Or.inr ((iUnion_mem_or_empty hEpos hEdiff
      (fun δ' => (atomE_invariant E split X Δ hΔ hEmne hsplit (n + 1)).2.1 (extendTrue δ'))
      ).resolve_left hne.ne_empty)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
end Scott1980.Neighborhood
