-- Prove2me | Theorems.hex_1c.hex_e2.Thm_P2M_GlobalTheory_MumCoef_shift_zero__f5585bc95652
-- name    : P2M_GlobalTheory_MumCoef_shift_zero__f5585bc95652
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:08.74643+00:00
-- url     : https://prove2.me/theorems/1ce21934-7aff-5623-82c9-8d707412b351
-- title:
--   P2 M Global Theory Mum Coef shift zero  f5585bc95652: P2 M Global Theory Mum Coef shift zero  f5585bc95652
-- statement:
--   The P2 M Global Theory Mum Coef shift zero  f5585bc95652 construction uses the P2 M Global Theory Mum Coef shift zero  f5585bc95652 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFormalSectionCoefficientFamily.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordFormalSectionCoefficientFamily.lean#L20-L22

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_05.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsMumfordFormalSectionTranslatesStatement
import Definitions.hex_28.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRelationCocycleInTranslationStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZeroStatement
import Definitions.hex_d5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFunctionalEquationOfAdicSumTermwiseStatement
import Definitions.hex_78.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordFormalSectionCoefficientFamily
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_7d.hex_a2.Thm_GlobalTheory_MatchTerm_Cl_shift
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_UU_ShiftExp_shift
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_ZH_Shift_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
open GlobalTheory GlobalTheory.MumCoef

theorem P2M_GlobalTheory_MumCoef_shift_zero__f5585bc95652 {X : Type} [AddCommGroup X] (h h' : X →+ X) (n j : ℤ) :
    shift h h' n j 0 = 0 := by sorry

alias «GlobalTheory».«MumCoef».«shift_zero'» := P2M_GlobalTheory_MumCoef_shift_zero__f5585bc95652
