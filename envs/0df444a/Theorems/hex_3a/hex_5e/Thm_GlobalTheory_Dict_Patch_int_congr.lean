-- Prove2me | Theorems.hex_3a.hex_5e.Thm_GlobalTheory_Dict_Patch_int_congr
-- name    : GlobalTheory.Dict.Patch.int_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:43.125334+00:00
-- url     : https://prove2.me/theorems/3a5ee553-2516-4ec2-a251-6b495021a214
-- title:
--   Patch: int congr
-- statement:
--   The Patch construction uses the int congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L49-L49

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Patch
open GlobalTheory.SW.Base
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem GlobalTheory.Dict.Patch.int_congr {x y : E} (h : IsIntegral ℤ x) (e : y = x) : IsIntegral ℤ y := by sorry
