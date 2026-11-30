-- Prove2me | Theorems.hex_05.hex_0c.Thm_GlobalTheory_PeriodFamily_periodComparison_of_gaussManinPeriods
-- name    : GlobalTheory.PeriodFamily.periodComparison_of_gaussManinPeriods
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:22.538805+00:00
-- url     : https://prove2.me/theorems/050c131b-f0ec-44e0-8e6e-d6901f7c6cf2
-- title:
--   Period Family: period Comparison of gauss Manin Periods
-- statement:
--   The Period Family construction uses the period Comparison of gauss Manin Periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodComparisonOfGaussManinPeriods.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodComparisonOfGaussManinPeriods.lean#L18-L28

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_fb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonOfGaussManinPeriods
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodFamily

theorem GlobalTheory.PeriodFamily.periodComparison_of_gaussManinPeriods (h : GlobalTheory.Published.GaussManinPeriods) : GlobalTheory.Published.PeriodComparison := by sorry
