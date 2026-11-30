-- Prove2me | Theorems.hex_2a.hex_55.Thm_GlobalTheory_SS_ProjLinePlaces_ampleCub_triv
-- name    : GlobalTheory.SS.ProjLinePlaces.ampleCub_triv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:09:53.586613+00:00
-- url     : https://prove2.me/theorems/2a55ad8d-a55c-477b-b672-77e52cc22628
-- title:
--   Proj Line Places: ample Cub triv
-- statement:
--   The Proj Line Places construction uses the ample Cub triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L139-L147

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_66.hex_36.Thm_GlobalTheory_SS_ampleCub_triv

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

theorem GlobalTheory.SS.ProjLinePlaces.ampleCub_triv {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsAffine G.left] :
    AmpleCub G (Inh.trivLB _) := by sorry
