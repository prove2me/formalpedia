-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.monoFix_le_preFix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:05:29.196011+00:00
-- url     : https://prove2.me/submissions/72054012-6b8b-488d-b1c5-e45935a8b92b

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Theorems.hex_57.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sInf_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a)
    {x : V.Element} (hx : f x ≤ x) : monoFix f ha ≤ x :=
  V.sInf_le (preFix f) ⟨a, ha⟩ hx
end Scott1980.Neighborhood.NeighborhoodSystem
