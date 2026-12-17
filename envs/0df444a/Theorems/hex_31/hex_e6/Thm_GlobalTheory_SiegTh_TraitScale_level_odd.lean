-- Prove2me | Theorems.hex_31.hex_e6.Thm_GlobalTheory_SiegTh_TraitScale_level_odd
-- name    : GlobalTheory.SiegTh.TraitScale.level_odd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:43:45.191528+00:00
-- url     : https://prove2.me/theorems/31e6e444-c160-56d9-bd90-f0b8079b66c2
-- title:
--   Trait Scale: level odd
-- statement:
--   The Trait Scale construction uses the level odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonScaleThetaConstantsAtTrait.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonScaleThetaConstantsAtTrait.lean#L36-L45

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_79.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsPrimitiveAtTraitStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_f1.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListRealisedSystemUpToRootsOfUnityStatement
import Definitions.hex_31.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedThetaSystemSectionGeneratesFieldFibres
import Definitions.hex_7e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolFibOfPoint
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTrait
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegTh GlobalTheory.SiegTh.TraitScale

theorem GlobalTheory.SiegTh.TraitScale.level_odd {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) :
    Odd (S.r * S.N) ∧ 3 ≤ S.r * S.N := by sorry
