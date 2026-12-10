-- Prove2me | solution 1 for GlobalTheory.DescNorm.RigidW.gm_rhoW_eq_gm_id_of_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:49:02.630085+00:00
-- url     : https://prove2.me/submissions/e19b9e6d-5dcf-43f0-bdd9-3f6be52c17b8

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_86.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalUnitTripleFibreProductInvariantSetGroupCoo
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_DescNorm_RigidW_rhoW_appTop
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_d7.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_comp_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DescNorm GlobalTheory.DescNorm.RigidW
namespace GlobalTheory.DescNorm.RigidW
theorem _root_.solution : ∀ (K : Type) [Field K] (A A' B : Over (Sp K)) [GrpObj B] (q : A ⟶ A'), IsAbelianScheme B →
    ∀ (D : Γ(Triple (q ▷ B).left, ⊤)ˣ) (w : Triple (q ▷ B).left), gm (rhoW q) w ⊤ D = gm (𝟙 _) w ⊤ D := by
  intro K _ A A' B _ q hB D w
  have := gm_comp_top (𝟙 _) (rhoW q) w D D (rhoW_appTop q hB D.val)
  rwa [Category.id_comp] at this
end GlobalTheory.DescNorm.RigidW
