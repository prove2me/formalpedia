-- Prove2me | Theorems.hex_28.hex_34.Thm_GlobalTheory_SS_FrobModel_frobG_frobOver
-- name    : GlobalTheory.SS.FrobModel.frobG_frobOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:34:49.522101+00:00
-- url     : https://prove2.me/theorems/28345dfb-e2bf-5221-a346-ad6c7f3a7780
-- title:
--   Frob Model: frob G frob Over
-- statement:
--   The Frob Model construction uses the frob G frob Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L263-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L263-L276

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
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.FrobModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw

theorem GlobalTheory.SS.FrobModel.frobG_frobOver {k : Type} [Field k] [Fintype k] (G : Over (Sp k)) [GrpObj G] :
    FrobG G (frobOver G) (Fintype.card k) := by sorry
