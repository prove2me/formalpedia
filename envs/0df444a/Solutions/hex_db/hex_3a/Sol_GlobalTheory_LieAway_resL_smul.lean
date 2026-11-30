-- Prove2me | solution 1 for GlobalTheory.LieAway.resL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:33.600234+00:00
-- url     : https://prove2.me/submissions/e010ed6e-6b38-4f3c-9e55-fa169d56a7fa

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Theorems.hex_bf.hex_8d.Thm_GlobalTheory_LieAway_pushR_resL
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_LieAway_pushR_smul
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_LieAway_hom_smul_eq
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (r : R)
variable {O O' : Type} [CommRing O] [CommRing O'] [IsCommMonObj G] (a : OAct O G)
  (a' : OAct O' (Chart.Gs G r))
namespace GlobalTheory.LieAway
theorem _root_.solution (c : R) (v : GlobalTheory.Serre.Lie a) :
    resL r a a' (c • v) = algebraMap R (Localization.Away r) c • resL r a a' v := by
  ext1
  apply Chart.pushR_inj G
  rw [pushR_smul, pushR_resL, pushR_resL, hom_smul_eq, Chart.res_scale]
  rfl
end GlobalTheory.LieAway
