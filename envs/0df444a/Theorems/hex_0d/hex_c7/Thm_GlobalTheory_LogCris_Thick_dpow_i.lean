-- Prove2me | Theorems.hex_0d.hex_c7.Thm_GlobalTheory_LogCris_Thick_dpow_i
-- name    : GlobalTheory.LogCris.Thick.dpow_i
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:57.123544+00:00
-- url     : https://prove2.me/theorems/0dc767ee-051b-5199-92e9-9a2689a5aa73
-- title:
--   Thick: dpow i
-- statement:
--   The Thick construction uses the dpow i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L176-L177

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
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
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}

theorem GlobalTheory.LogCris.Thick.dpow_i (T : Thick L) (n : ℕ) {x : b.R} (hx : x ∈ b.I) : T.δ.dpow n (T.i x) = T.i (b.γ.dpow n x) := by sorry
