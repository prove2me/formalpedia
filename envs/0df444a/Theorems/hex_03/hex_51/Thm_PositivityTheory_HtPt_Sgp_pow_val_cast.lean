-- Prove2me | Theorems.hex_03.hex_51.Thm_PositivityTheory_HtPt_Sgp_pow_val_cast
-- name    : PositivityTheory.HtPt.Sgp.pow_val_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:49:06.953938+00:00
-- url     : https://prove2.me/theorems/03511441-aa5d-50f9-9ff3-85e8c1b98dac
-- title:
--   Sgp: pow val cast
-- statement:
--   The Sgp construction uses the pow val cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L100-L103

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

theorem PositivityTheory.HtPt.Sgp.pow_val_cast {U : Type} [Monoid U] {p m : ℕ} [NeZero p] [NeZero m] (h : p ∣ m) {ζ : U} (hζ : ζ ^ p = 1)
    (z : ZMod m) : ζ ^ (ZMod.castHom h (ZMod p) z).val = ζ ^ z.val := by sorry
