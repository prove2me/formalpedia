-- Prove2me | Theorems.hex_3c.hex_60.Thm_GlobalTheory_CM_LatData_rt0_ne_neg
-- name    : GlobalTheory.CM.LatData.rt0_ne_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:16.390413+00:00
-- url     : https://prove2.me/theorems/3c60d490-4e5e-5b96-987b-12d404561963
-- title:
--   Lat Data: rt0 ne neg
-- statement:
--   The Lat Data construction uses the rt0 ne neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqSmulOfFinrankOne.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqSmulOfFinrankOne.lean#L44-L48

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_61.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqSmulOfFinrankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.LatData.rt0_ne_neg (H : Host E) : H.rt0 ≠ -H.rt0 := by sorry
