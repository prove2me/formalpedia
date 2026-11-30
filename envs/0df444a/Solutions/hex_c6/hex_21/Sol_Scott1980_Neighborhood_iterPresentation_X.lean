-- Prove2me | solution 1 for Scott1980.Neighborhood.iterPresentation_X
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:53.806158+00:00
-- url     : https://prove2.me/submissions/9b9b52a8-2c1d-408b-a9bf-54595243ce10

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
theorem _root_.solution (t : ℕ) : (iterPresentation P).X t = iterEnum P t := rfl
end Scott1980.Neighborhood
