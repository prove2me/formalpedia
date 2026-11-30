-- Prove2me | Theorems.hex_1d.hex_92.Thm_GlobalTheory_PicGlue_isOn_top
-- name    : GlobalTheory.PicGlue.isOn_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:36.451646+00:00
-- url     : https://prove2.me/theorems/1d92695c-32ac-5415-b646-5888fefe0649
-- title:
--   Pic Glue: is On top
-- statement:
--   The Pic Glue construction uses the is On top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WhiskerLeftEqLift.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/WhiskerLeftEqLift.lean#L39-L40

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PicGlue
variable {X Y : Scheme.{0}}

theorem GlobalTheory.PicGlue.isOn_top {L : LB X} (hL : L.IsLB) : IsOn ⊤ L := by sorry
