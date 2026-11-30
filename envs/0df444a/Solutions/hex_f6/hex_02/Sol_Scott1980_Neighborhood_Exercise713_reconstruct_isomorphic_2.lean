-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.reconstruct_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:25.594203+00:00
-- url     : https://prove2.me/submissions/d99c0039-d283-43e7-a5d9-fe465e0d5ef2

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}
theorem _root_.solution (P : ComputablePresentation V) : reconstruct P ≅ᴰ V  := by
  exact ⟨(Scott1980.Neighborhood.Exercise713.reconIso P).symm⟩

