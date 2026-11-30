-- Prove2me | Theorems.hex_13.hex_0c.Thm_P2M_GlobalTheory_GtAn__shift_be_44cc5ee77d7f
-- name    : P2M_GlobalTheory_GtAn__shift_be_44cc5ee77d7f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:57:15.221291+00:00
-- url     : https://prove2.me/theorems/130cab6c-b9a7-4d75-886d-47024834d246
-- title:
--   P2 M Global Theory Gt An  shift be 44cc5ee77d7f: P2 M Global Theory Gt An  shift be 44cc5ee77d7f
-- statement:
--   The P2 M Global Theory Gt An  shift be 44cc5ee77d7f construction uses the P2 M Global Theory Gt An  shift be 44cc5ee77d7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L167-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L167-L173

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtAn₀
variable {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn₀ a)

theorem P2M_GlobalTheory_GtAn__shift_be_44cc5ee77d7f : letI := H.starRing; ∀ (w : ℂ) (la : Λ.A.La),
    IsTorusPt (Λ.ex₀ (w • Λ.A.N la)) fun x => eTwoPi (w * a.be (Λ.y la) x) := by sorry

alias «GlobalTheory».«GtAn₀».«shift_be» := P2M_GlobalTheory_GtAn__shift_be_44cc5ee77d7f
