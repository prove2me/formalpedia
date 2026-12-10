-- Prove2me | Theorems.hex_19.hex_d2.Thm_GlobalTheory_DescNorm_RigidW_rhoW_appTop
-- name    : GlobalTheory.DescNorm.RigidW.rhoW_appTop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:47:54.593858+00:00
-- url     : https://prove2.me/theorems/19d2bda2-0860-5c7c-b33b-cab505e75b84
-- title:
--   Rigid W: rho W app Top
-- statement:
--   The Rigid W construction uses the rho W app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalUnitTripleFibreProductInvariantSetGroupCoo.lean#L143-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalUnitTripleFibreProductInvariantSetGroupCoo.lean#L143-L162

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_86.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalUnitTripleFibreProductInvariantSetGroupCoo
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
variable {K : Type} [Field K] {A A' B : Over (Sp K)} [GrpObj B] (q : A ⟶ A')

theorem GlobalTheory.DescNorm.RigidW.rhoW_appTop (hB : IsAbelianScheme B) (D : Γ(Triple (q ▷ B).left, ⊤)) : (rhoW q).appTop.hom D = D := by sorry
