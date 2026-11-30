-- Prove2me | Theorems.hex_10.hex_cf.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_geom_mul
-- name    : PositivityTheory.RgJS.ElementarySymmetricRelation.geom_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:50.919188+00:00
-- url     : https://prove2.me/theorems/10cf19a0-4269-5ddd-b317-363cf87cdd7c
-- title:
--   Elementary Symmetric Relation: geom mul
-- statement:
--   The Elementary Symmetric Relation construction uses the geom mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L13-L20

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}

theorem PositivityTheory.RgJS.ElementarySymmetricRelation.geom_mul (a : ℂ) : (PowerSeries.mk fun n => a ^ n : PowerSeries ℂ) * (1 - C a * X) = 1 := by sorry
