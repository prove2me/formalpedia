-- Prove2me | Theorems.hex_01.hex_95.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeIdentityCharacter_hostChar_ne_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.hostChar_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:32.790373+00:00
-- url     : https://prove2.me/theorems/019528d0-541c-53ae-b7bc-114377a64d5c
-- title:
--   Degree Identity Character: host Char ne one
-- statement:
--   The Degree Identity Character construction uses the host Char ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DegreeIdentityCharacter.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DegreeIdentityCharacter.lean#L28-L34

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter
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
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.hostChar_ne_one (H : Host E) : hostChar H ≠ 1 := by sorry
