-- Prove2me | Theorems.hex_40.hex_c7.Thm_GlobalTheory_SS_ProjLinePlaces_not_frobG_unit_rat
-- name    : GlobalTheory.SS.ProjLinePlaces.not_frobG_unit_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:09:59.725796+00:00
-- url     : https://prove2.me/theorems/40c7624b-871b-4204-b297-9d068ef877ed
-- title:
--   Proj Line Places: not frob G unit rat
-- statement:
--   The Proj Line Places construction uses the not frob G unit rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L188-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L188-L198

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

theorem GlobalTheory.SS.ProjLinePlaces.not_frobG_unit_rat {q : ℕ} (hq : 2 ≤ q) : ¬ FrobG (𝟙_ (Over (Sp ℚ))) 1 q := by sorry
