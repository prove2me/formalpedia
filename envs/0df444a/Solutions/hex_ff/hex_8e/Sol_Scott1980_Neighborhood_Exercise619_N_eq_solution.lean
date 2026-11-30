-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.N_eq_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:25.491883+00:00
-- url     : https://prove2.me/submissions/a13f2df1-2590-4af3-94dd-57f5c4f6a3f1

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
import Theorems.hex_3f.hex_1e.Thm_Scott1980_Neighborhood_Exercise619_NExpr_rooted
import Theorems.hex_85.hex_03.Thm_Scott1980_Neighborhood_Exercise619_gExists_singleton_subsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ (NExpr.obj (singletonSys Γ h)).sys :=
  gExists_singleton_subsystem NExpr NExpr_rooted
end Scott1980.Neighborhood.Exercise619
