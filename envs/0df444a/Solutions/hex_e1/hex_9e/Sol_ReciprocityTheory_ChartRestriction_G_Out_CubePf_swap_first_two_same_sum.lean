-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.CubePf.swap_first_two_same_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:01:16.049048+00:00
-- url     : https://prove2.me/submissions/82fcda63-644f-46f1-898b-b78d0cec6ec5

import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Theorems.hex_ef.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_sameSum_of_factor_loc
import Theorems.hex_f7.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_fam_eq
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_e8.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_swapFirstTwo_proj_prod
import Theorems.hex_ac.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_swapFirstTwo_fiber_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi CubeCoordinateSums
variable {S : Scheme.{0}} (H : Over S) [GrpObj H] [IsCommMonObj H]
namespace ReciprocityTheory.ChartRestriction.G.Out.CubePf
theorem _root_.solution :
    LB.SameSum (thφ H (x3 H)) thε
      (fun k => (lift (x3 H 1) (lift (x3 H 0) (x3 H 2))).left ≫ thφ H (x3 H) k) thε := by
  classical
  have h1 : thφ H (x3 H) = fun k => (fun J : Finset (Fin 3) => (∏ l ∈ J, x3 H l).left) k.down :=
    funext fun k => th_eq H k
  have h2 : (fun k => (lift (x3 H 1) (lift (x3 H 0) (x3 H 2))).left ≫ thφ H (x3 H) k) =
      fun k => (fun J : Finset (Fin 3) => (∏ l ∈ J, x3 H l).left) (k.down.biUnion swapFirstTwoSubsets) :=
    funext fun k => fam_eq H _ (x3 H) swapFirstTwoSubsets (swapFirstTwo_proj_prod H) (by decide) k
  rw [h2, h1]
  exact sameSum_of_factor_loc (fun J : Finset (Fin 3) => (∏ l ∈ J, x3 H l).left)
    (fun k : thK => k.down) (fun k : thK => k.down.biUnion swapFirstTwoSubsets) thε thε swapFirstTwo_fiber_sum
end ReciprocityTheory.ChartRestriction.G.Out.CubePf
