-- Prove2me | Theorems.hex_1f.hex_d1.Thm_P2M_GlobalTheory_Mum_Two_KeyDvr_act_zero__10192bd21c35
-- name    : P2M_GlobalTheory_Mum_Two_KeyDvr_act_zero__10192bd21c35
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:41.799485+00:00
-- url     : https://prove2.me/theorems/1fd106ae-04f6-58b0-a4de-2c3970826626
-- title:
--   P2 M Global Theory Mum Two Key Dvr act zero  10192bd21c35: P2 M Global Theory Mum Two Key Dvr act zero  10192bd21c35
-- statement:
--   The P2 M Global Theory Mum Two Key Dvr act zero  10192bd21c35 construction uses the P2 M Global Theory Mum Two Key Dvr act zero  10192bd21c35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitTorsionPointMapCommutesCharInjectiveHom.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitTorsionPointMapCommutesCharInjectiveHom.lean#L22-L30

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointEndomorphismImageEqMovedGtPoint
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharactersStatement
import Definitions.hex_5c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedConvolutionCancelInjectiveLatticeHomStatement
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionCrossRelationIffOfThetaActionStatement
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCrossRelationSectionsAmpleSourcePowerStatement
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRelStatement
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitTorsionPointMapCommutesCharInjectiveHom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.KeyDvr
open GlobalTheory.TorusExt GlobalTheory.UT.CoefBasic GlobalTheory.UT.EndTors
attribute [local instance] gtGroup

theorem P2M_GlobalTheory_Mum_Two_KeyDvr_act_zero__10192bd21c35 {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R} (b : D₁.P.A ⟶ D₂.P.A) [IsMonHom b]
    (h : D₂.X →+ D₁.X) {F : Type} [Field F] [Algebra (FractionRing R) F] {o₁ : GtPtF D₁ F} {o₂ : GtPtF D₂ F}
    (h₁ : o₁.IsZero) (h₂ : o₂.IsZero) : Act D₁ D₂ b h o₁ o₂ := by sorry

alias «GlobalTheory».«Mum».«Two».«KeyDvr».«act_zero₂» := P2M_GlobalTheory_Mum_Two_KeyDvr_act_zero__10192bd21c35
