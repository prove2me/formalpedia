-- Prove2me | Theorems.hex_30.hex_bf.Thm_GlobalTheory_PicGlue_AddCls_pull_eq_zero_of_unit
-- name    : GlobalTheory.PicGlue.AddCls.pull_eq_zero_of_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:47.043495+00:00
-- url     : https://prove2.me/theorems/30bf68d2-de2e-59c7-92dd-a8307263b566
-- title:
--   Add Cls: pull eq zero of unit
-- statement:
--   The Add Cls construction uses the pull eq zero of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullLiftOneEqZero.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullLiftOneEqZero.lean#L25-L41

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_c9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueRigidifiedLineBundleClassesStatement
import Definitions.hex_9d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreimageSectionsBijectiveAbelianSchemeSndStatement
import Definitions.hex_06.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhiskerLeftIsOpenImmersionRange
import Definitions.hex_98.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePicClassOfLocallyAdditiveStatement
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullLiftOneEqZero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PicGlue
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]

theorem GlobalTheory.PicGlue.AddCls.pull_eq_zero_of_unit {T Z : Over S} (z : Z ⟶ T) {c : Pic (A ⊗ Z).left} (h : AddCls A c)
    {T' : Scheme.{0}} (t : T' ⟶ (A ⊗ Z).left) (s : T' ⟶ T.left)
    (hts : t ≫ (A ◁ z).left = s ≫ (lift (1 : T ⟶ A) (𝟙 T)).left) : CechPic.pull t c = 0 := by sorry
