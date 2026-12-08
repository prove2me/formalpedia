-- Prove2me | solution 3 for Scott1980.Neighborhood.bitSelect_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:09.712169+00:00
-- url     : https://prove2.me/submissions/859d3c1d-7bc2-4f59-a843-9e97b8ca1896

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
theorem solution (e : ℕ) (L : List ℕ) (b : ℕ) :
    bitSelect (e :: L) b =
      if b % 2 = 1 then e :: bitSelect L (b / 2) else bitSelect L (b / 2) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bitSelect; first | rfl | omega | ring | norm_num | simp_all | grind)
