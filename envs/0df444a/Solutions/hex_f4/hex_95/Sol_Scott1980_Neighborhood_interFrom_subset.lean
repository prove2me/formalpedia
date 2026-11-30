-- Prove2me | solution 1 for Scott1980.Neighborhood.interFrom_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:21.267416+00:00
-- url     : https://prove2.me/submissions/b1de8e4e-708d-4185-b5d8-840ca8d67bbc

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_30.hex_71.Thm_Scott1980_Neighborhood_mem_interFrom

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
namespace Scott1980.Neighborhood
theorem _root_.solution {A : Set α} {js : List ℕ} : interFrom P A js ⊆ A :=
  fun _ hz => (mem_interFrom P |>.mp hz).1
end Scott1980.Neighborhood
