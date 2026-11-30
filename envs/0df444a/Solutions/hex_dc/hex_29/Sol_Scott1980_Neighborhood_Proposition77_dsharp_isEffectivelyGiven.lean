-- Prove2me | solution 1 for Scott1980.Neighborhood.Proposition77.dsharp_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:56:37.502889+00:00
-- url     : https://prove2.me/submissions/1d0bba7b-b49d-44d6-825b-a9ef34fa7b79

import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (fcons feq finter : ℕ → ℕ)
namespace Scott1980.Neighborhood.Proposition77
theorem _root_.solution (P : ComputablePresentation D)
    (hD : ∀ X, D.mem X → X.Nonempty) :
    (Dsharp D hD).IsEffectivelyGiven :=
  ⟨dsharpPresentation P hD⟩
end Scott1980.Neighborhood.Proposition77
