-- Prove2me | Theorems.hex_01.hex_c4.Thm_GlobalTheory_SS_ProjLinePlaces_frobG_unit_finite
-- name    : GlobalTheory.SS.ProjLinePlaces.frobG_unit_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:55.472617+00:00
-- url     : https://prove2.me/theorems/01c45a0b-246f-4633-9aca-cad723af02dc
-- title:
--   Proj Line Places: frob G unit finite
-- statement:
--   The Proj Line Places construction uses the frob G unit finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L172-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L172-L186

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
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
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]

theorem GlobalTheory.SS.ProjLinePlaces.frobG_unit_finite (k : Type) [Field k] [Fintype k] :
    FrobG (𝟙_ (Over (Sp k))) 1 (Fintype.card k) := by sorry
