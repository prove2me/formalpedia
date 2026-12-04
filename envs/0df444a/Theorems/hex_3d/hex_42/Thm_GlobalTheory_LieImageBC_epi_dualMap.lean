-- Prove2me | Theorems.hex_3d.hex_42.Thm_GlobalTheory_LieImageBC_epi_dualMap
-- name    : GlobalTheory.LieImageBC.epi_dualMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:47:55.347244+00:00
-- url     : https://prove2.me/theorems/3d420ea1-34d9-5c8e-bce4-c646ec89dd07
-- title:
--   Lie Image BC: epi dual Map
-- statement:
--   The Lie Image BC construction uses the epi dual Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieImageCompatibleWithBaseChange.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LieImageCompatibleWithBaseChange.lean#L42-L52

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_96.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieImageCompatibleWithBaseChange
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.LieImageBC

theorem GlobalTheory.LieImageBC.epi_dualMap {K L : Type} [Field K] [Field L] (φ : K →+* L) : Epi (spMap (dualMap φ)) := by sorry
