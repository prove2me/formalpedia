-- Prove2me | Theorems.hex_13.hex_5b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMCurveHermitianForms_cmHost_bar_halfIntegerGenerator
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.cmHost_bar_halfIntegerGenerator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:08.992304+00:00
-- url     : https://prove2.me/theorems/135b4cbd-464d-485f-a8f0-fbf7045ecbba
-- title:
--   CMCurve Hermitian Forms: cm Host bar half Integer Generator
-- statement:
--   The CMCurve Hermitian Forms construction uses the cm Host bar half Integer Generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CMCurveHermitianForms.lean#L102-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CMCurveHermitianForms.lean#L102-L123

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.cmHost_bar_halfIntegerGenerator (H : Host E) : H.bar H.w0 = 1 - H.w0 := by sorry
