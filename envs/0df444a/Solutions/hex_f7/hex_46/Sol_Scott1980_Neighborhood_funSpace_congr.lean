-- Prove2me | solution 1 for Scott1980.Neighborhood.funSpace_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:54:07.478437+00:00
-- url     : https://prove2.me/submissions/5a47d9f1-938c-4c7d-8a0e-9c4d7670c4e8

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_ca.hex_8b.Def_Scott1980_Neighborhood_Exercise324
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution (h0 : V₀ ≅ᴰ V₀') (h1 : V₁ ≅ᴰ V₁') :
    funSpace V₀ V₁ ≅ᴰ funSpace V₀' V₁' :=
  h0.elim fun e0 => h1.elim fun e1 => ⟨funSpaceCongrOrderIso e0 e1⟩
end Scott1980.Neighborhood
