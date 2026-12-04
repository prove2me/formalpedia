-- Prove2me | Theorems.hex_3c.hex_a6.Thm_GlobalTheory_LeviFactor_Model_glPart_inf_uPart
-- name    : GlobalTheory.LeviFactor.Model.glPart_inf_uPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:41:01.352475+00:00
-- url     : https://prove2.me/theorems/3ca6a39e-3f17-53b7-95c5-af93ffb8927a
-- title:
--   Model: gl Part inf u Part
-- statement:
--   The Model construction uses the gl Part inf u Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NegNotMemSpecialLinearPartUnitaryOneOne.lean#L25-L29

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.LeviFactor.Model.glPart_inf_uPart (hW : IsIsoFlag ε j W) : glPart ε W ⊓ uPart ε (W (Fin.last a)) = ⊥ := by sorry
