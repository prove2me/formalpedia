-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem614.key_rho
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:23.188306+00:00
-- url     : https://prove2.me/submissions/92ee626f-9c7e-45d3-a28f-d6ccdeeb1701

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
import Theorems.hex_8a.hex_5d.Thm_Scott1980_Neighborhood_Theorem614_transport_heq
import Theorems.hex_4e.hex_c0.Thm_Scott1980_Neighborhood_Theorem614_isoOfEq_conj
import Theorems.hex_b8.hex_b7.Thm_Scott1980_Neighborhood_Theorem614_map_rho_heq
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}
namespace Scott1980.Neighborhood.Theorem614
theorem _root_.solution (s : Setup.{w}) (n : ℕ) :
    rho s (n + 1) = (colimIso s).hom ⊚ Tmap_rho s n ⊚ (colimIso s).inv := by
  rw [show (colimIso s).hom = (isoOfEq (colimObj_eq s)).hom from rfl,
      show (colimIso s).inv = (isoOfEq (colimObj_eq s)).inv from rfl,
      isoOfEq_conj (colimObj_eq s) (Tmap_rho s n)]
  apply eq_of_heq
  exact HEq.trans (map_rho_heq s n).symm
    (transport_heq (colimObj_eq s) (Tmap_rho s n)).symm
end Scott1980.Neighborhood.Theorem614
