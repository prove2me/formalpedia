-- Prove2me | Theorems.hex_3f.hex_d3.Thm_P2M_GlobalTheory_GtAn__A_dvd_be_e93e05786067
-- name    : P2M_GlobalTheory_GtAn__A_dvd_be_e93e05786067
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:59:37.217192+00:00
-- url     : https://prove2.me/theorems/3fd3f9c7-a3d7-5c7c-b98d-3a01f70e000a
-- title:
--   P2 M Global Theory Gt An  A dvd be e93e05786067: P2 M Global Theory Gt An  A dvd be e93e05786067
-- statement:
--   The P2 M Global Theory Gt An  A dvd be e93e05786067 construction uses the P2 M Global Theory Gt An  A dvd be e93e05786067 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean#L181-L185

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

theorem P2M_GlobalTheory_GtAn__A_dvd_be_e93e05786067 : letI := H.starRing; ∀ x y, (l.A : ℤ) ∣ Λ.A.be x y := by sorry

alias «GlobalTheory».«GtAn₀».«A_dvd_be» := P2M_GlobalTheory_GtAn__A_dvd_be_e93e05786067
