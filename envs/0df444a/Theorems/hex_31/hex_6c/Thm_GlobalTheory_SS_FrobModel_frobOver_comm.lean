-- Prove2me | Theorems.hex_31.hex_6c.Thm_GlobalTheory_SS_FrobModel_frobOver_comm
-- name    : GlobalTheory.SS.FrobModel.frobOver_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:20.650805+00:00
-- url     : https://prove2.me/theorems/316c0dac-fa96-43f2-82bc-d17aa4f97342
-- title:
--   Frob Model: frob Over comm
-- statement:
--   The Frob Model construction uses the frob Over comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L260-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NotFrobGUnitRat.lean#L260-L261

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

theorem GlobalTheory.SS.FrobModel.frobOver_comm {k : Type} [Field k] [Fintype k] {X Y : Over (Sp k)} (f : X ⟶ Y) :
    frobOver X ≫ f = f ≫ frobOver Y := by sorry
