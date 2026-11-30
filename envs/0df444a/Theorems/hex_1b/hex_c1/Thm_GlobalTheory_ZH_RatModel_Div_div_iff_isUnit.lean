-- Prove2me | Theorems.hex_1b.hex_c1.Thm_GlobalTheory_ZH_RatModel_Div_div_iff_isUnit
-- name    : GlobalTheory.ZH.RatModel.Div.div_iff_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:35:10.965293+00:00
-- url     : https://prove2.me/theorems/1bc1ad8c-8412-50bc-b3fc-9cb4c1d24e0c
-- title:
--   Div: div iff is Unit
-- statement:
--   The Div construction uses the div iff is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/InducedModelMorphismCompStructureMap.lean#L410-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/InducedModelMorphismCompStructureMap.lean#L410-L426

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}

theorem GlobalTheory.ZH.RatModel.Div.div_iff_isUnit {J : Type} {t : J → Ω} {i : J} {z : M.Z} (h : M.Div t i z) (k : J) :
    M.Div t k z ↔ IsUnit (⟨t k / t i, h.2 k⟩ : M.O z) := by sorry
