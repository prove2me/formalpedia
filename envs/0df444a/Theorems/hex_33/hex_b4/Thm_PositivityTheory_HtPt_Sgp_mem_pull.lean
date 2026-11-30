-- Prove2me | Theorems.hex_33.hex_b4.Thm_PositivityTheory_HtPt_Sgp_mem_pull
-- name    : PositivityTheory.HtPt.Sgp.mem_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:19.666537+00:00
-- url     : https://prove2.me/theorems/33b457b9-3b00-54ee-a939-f4e1c02b5ca5
-- title:
--   Sgp: mem pull
-- statement:
--   The Sgp construction uses the mem pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L125-L127

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem PositivityTheory.HtPt.Sgp.mem_pull {X Y : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (φ : X ≃+ Y) (AA : HopfOrder (C := C) R Y) (g : X → C) :
    g ∈ (hopfPull φ AA).carrier ↔ ∃ f ∈ AA.carrier, (fun x => f (φ x)) = g := by sorry
