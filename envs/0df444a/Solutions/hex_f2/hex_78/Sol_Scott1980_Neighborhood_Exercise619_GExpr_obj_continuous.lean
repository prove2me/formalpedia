-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.GExpr.obj_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:01.426562+00:00
-- url     : https://prove2.me/submissions/06734f16-3a21-46ce-8337-a360cb1c97bf

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_67.hex_27.Thm_Scott1980_Neighborhood_Exercise619_GExpr_obj_subsystem
import Theorems.hex_dd.hex_e9.Thm_Scott1980_Neighborhood_Exercise619_GExpr_obj_continuous_mp
import Theorems.hex_96.hex_4f.Thm_Scott1980_Neighborhood_Exercise619_FExpr_obj_continuous_mp
import Theorems.hex_b1.hex_14.Thm_Scott1980_Neighborhood_Exercise619_FExpr_obj_subsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
namespace GExpr
theorem _root_.solution (T : GExpr) {ℱ : Set ScottSys} {U : ScottSys}
    (hdir : DirectedOn (fun a b => a.sys ◁ b.sys) ℱ) (hne : ℱ.Nonempty)
    (hsub : ∀ D ∈ ℱ, D.sys ◁ U.sys) (hU : ∀ X, U.sys.mem X ↔ ∃ D ∈ ℱ, D.sys.mem X)
    (W : Set Str) : (T.obj U).sys.mem W ↔ ∃ D ∈ ℱ, (T.obj D).sys.mem W := by
  refine ⟨T.obj_continuous_mp hdir hne hsub hU, ?_⟩
  rintro ⟨D, hD, hmem⟩
  exact (T.obj_subsystem (hsub D hD)).sub hmem
end GExpr
end Scott1980.Neighborhood.Exercise619
