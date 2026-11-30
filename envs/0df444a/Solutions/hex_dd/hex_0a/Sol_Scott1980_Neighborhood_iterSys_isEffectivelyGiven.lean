-- Prove2me | solution 1 for Scott1980.Neighborhood.iterSys_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:21.09534+00:00
-- url     : https://prove2.me/submissions/ca40a534-3ff9-474a-b269-f9382ab2c810

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
open Domain.Recursive
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
variable {P}
namespace Scott1980.Neighborhood
theorem _root_.solution (e : V.IsEffectivelyGiven) :
    (iterSys V).IsEffectivelyGiven := by
  obtain ⟨Q⟩ := e
  exact ⟨iterPresentation (P := Q)⟩
end Scott1980.Neighborhood
